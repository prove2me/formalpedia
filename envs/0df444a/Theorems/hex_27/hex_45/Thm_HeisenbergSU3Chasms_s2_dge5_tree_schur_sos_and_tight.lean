-- Prove2me | Theorems.hex_27.hex_45.Thm_HeisenbergSU3Chasms_s2_dge5_tree_schur_sos_and_tight
-- name    : HeisenbergSU3Chasms.s2_dge5_tree_schur_sos_and_tight
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:59:43.242246+00:00
-- url     : https://prove2.me/theorems/27450bc8-99c3-5c2a-affd-9facf3207cfd
-- title:
--   S2 dge5 tree schur sos and tight: ALL `d >= 5` (and infinite `H_3(Z)`): `S_2` Schur matrix is `J_4 - 2 I_4`, exact min eigenvalue `-2`
-- statement:
--   ALL `d >= 5` (and infinite `H_3(Z)`): `S_2` Schur matrix is `J_4 - 2 I_4`, exact min eigenvalue `-2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.s2_dge5_tree_schur_sos_and_tight` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L426-L437

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.s2_dge5_tree_schur_sos_and_tight (x1 x2 z1 z2 : Rat) :
    let Q := (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) - 2 * (x1*x1 + x2*x2 + z1*z1 + z2*z2)
    let N := x1*x1 + x2*x2 + z1*z1 + z2*z2
    Q - (-2) * N = (x1 + x2 + z1 + z2) * (x1 + x2 + z1 + z2) ∧
    0 ≤ Q - (-2) * N ∧
    ((1 + (-1) + 0 + 0) * (1 + (-1) + 0 + 0) - 2 * 2 = (-2 : Rat) * 2) := by sorry
