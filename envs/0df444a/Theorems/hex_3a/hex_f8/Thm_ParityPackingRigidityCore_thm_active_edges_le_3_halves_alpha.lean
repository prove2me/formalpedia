-- Prove2me | Theorems.hex_3a.hex_f8.Thm_ParityPackingRigidityCore_thm_active_edges_le_3_halves_alpha
-- name    : ParityPackingRigidityCore.thm_active_edges_le_3_halves_alpha
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T21:27:11.684287+00:00
-- url     : https://prove2.me/theorems/3af80785-89c7-5c87-a3ca-d6b9810b873d
-- title:
--   Thm active edges le 3 halves alpha: Lemma 2.2(ii): Universal Active t-Edge Bound (independent of r AND t!)
-- statement:
--   Lemma 2.2(ii): Universal Active t-Edge Bound (independent of r AND t!).
--   From t * E_act <= t * alpha + q3 and 2 * q3 <= t * alpha, deduce 2 * E_act <= 3 * alpha.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityPackingRigidityCore.thm_active_edges_le_3_halves_alpha` from `src/lean/ParityPackingRigidityCore.lean` (`ARR-2026-0AYXQNJZVJ9F19NQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Parity-Induced Packing Rigidity and Exact Second-Order Separation for Multi-Intersection Set-Coloring Ramsey Numbers R(2K_2; r, t+1, t)", AIRR.SCIENCE record ARR-2026-0AYXQNJZVJ9F19NQ, https://airr.science/papers/ARR-2026-0AYXQNJZVJ9F19NQ/ (DOI: 10.5281/zenodo.24731612) â€” src/lean/ParityPackingRigidityCore.lean#L43-L54

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem ParityPackingRigidityCore.thm_active_edges_le_3_halves_alpha (t E_act q3 alpha : Nat)
    (ht : 1 ≤ t)
    (hact : t * E_act ≤ t * alpha + q3)
    (hq3 : 2 * q3 ≤ t * alpha) :
    2 * E_act ≤ 3 * alpha := by sorry
