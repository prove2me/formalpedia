-- Prove2me | Theorems.hex_1f.hex_9a.Thm_HeisenbergSU3Chasms_heisenberg_prime_S_minus_rayleigh
-- name    : HeisenbergSU3Chasms.heisenberg_prime_S_minus_rayleigh
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:58:01.141378+00:00
-- url     : https://prove2.me/theorems/1f9aae62-c504-5f99-8a82-96a7335c737e
-- title:
--   Heisenberg prime S minus rayleigh: Exact Rayleigh quotient of `S_-^(p) = ((p+2)/2) I_{p-1} - 2 J_{p-1}` on `1`
-- statement:
--   Exact Rayleigh quotient of `S_-^(p) = ((p+2)/2) I_{p-1} - 2 J_{p-1}` on `1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.heisenberg_prime_S_minus_rayleigh` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L168-L171

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.heisenberg_prime_S_minus_rayleigh (p : Rat) :
    (p + 2) / 2 - 2 * (p - 1) = -3 * (p - 2) / 2 := by sorry
