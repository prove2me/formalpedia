-- Prove2me | Theorems.hex_3e.hex_a9.Thm_HeisenbergSU3Chasms_s2_d4_schur_sos_and_tight
-- name    : HeisenbergSU3Chasms.s2_d4_schur_sos_and_tight
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:59:37.476541+00:00
-- url     : https://prove2.me/theorems/3ea9d239-f0e2-5468-a493-4ae44b5d3739
-- title:
--   S2 d4 schur sos and tight: `d = 4`: `S_2` Schur matrix `[[0,0,1,1],[0,0,1,1],[1,1,0,0],[1,1,0,0]]` has exact min eigenvalue `-2`
-- statement:
--   `d = 4`: `S_2` Schur matrix `[[0,0,1,1],[0,0,1,1],[1,1,0,0],[1,1,0,0]]` has exact min eigenvalue `-2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.s2_d4_schur_sos_and_tight` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L411-L424

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.s2_d4_schur_sos_and_tight (x1 x2 z1 z2 : Rat) :
    let Q := 2 * (x1 + x2) * (z1 + z2)
    let N := x1*x1 + x2*x2 + z1*z1 + z2*z2
    0 ≤ Q - (-2) * N ∧ (2 * (1 + 1) * (-1 + (-1)) = (-2 : Rat) * 4) := by sorry
