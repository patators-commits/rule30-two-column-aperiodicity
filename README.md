# Mutual Two-Column Aperiodicity and Linear-Horizon Central Bit Switching in Wolfram's Rule 30

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25664125.svg)](https://doi.org/10.5281/zenodo.25664125)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional Lean 4.37.1 + Mathlib v4.37.1 formalization (zero sorry, zero native_decide) proving that no two distinct spatial columns i < j of Stephen Wolfram's Rule 30 cellular automaton from a single seed can both be eventually periodic, and that the center column flips value within every time window [N, 4N + 5].

## Verified Theorems (`Lean 4.37.1`, `0 sorry`, `0 native_decide`)

- `Rule30.two_columns_not_eventually_periodic`
- `Rule30.centerColumn_changes`
- `Rule30.other_columns_of_center_periodic`
