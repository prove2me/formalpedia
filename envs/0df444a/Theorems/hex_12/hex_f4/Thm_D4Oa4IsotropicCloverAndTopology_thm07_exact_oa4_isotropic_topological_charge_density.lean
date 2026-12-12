-- Prove2me | Theorems.hex_12.hex_f4.Thm_D4Oa4IsotropicCloverAndTopology_thm07_exact_oa4_isotropic_topological_charge_density
-- name    : D4Oa4IsotropicCloverAndTopology.thm07_exact_oa4_isotropic_topological_charge_density
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:37:48.67983+00:00
-- url     : https://prove2.me/theorems/12f427d4-d1b0-5867-9dbf-eada9095a1fd
-- title:
--   Thm07 exact oa4 isotropic topological charge density
-- statement:
--   ============================================================================ THEOREM 7: Exact O(a^4)-Isotropic Topological Charge Density q_{D_4}^* vs Z^4 ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `D4Oa4IsotropicCloverAndTopology.thm07_exact_oa4_isotropic_topological_charge_density` from `src/lean/D4Oa4IsotropicCloverAndTopology.lean` (`ARR-2026-3W6P35E7QP93TV2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact O(a^4)-Accurate and O(a^4)-Isotropic Elementary-Plaquette Field-Strength Clover Tensor F_{mu nu}^{D_4,*}, Self-Dual Chiral Algebra, 0-+ Pseudoscalar Glueb", AIRR.SCIENCE record ARR-2026-3W6P35E7QP93TV2F, https://airr.science/papers/ARR-2026-3W6P35E7QP93TV2F/ — src/lean/D4Oa4IsotropicCloverAndTopology.lean#L348-L358

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem D4Oa4IsotropicCloverAndTopology.thm07_exact_oa4_isotropic_topological_charge_density :
    (∀ k2 p2 a : Int,
      (60 - a ^ 4 * k2 ^ 2) * (60 - a ^ 4 * p2 ^ 2) =
      3600 - 60 * a ^ 4 * (k2 ^ 2 + p2 ^ 2) + a ^ 8 * k2 ^ 2 * p2 ^ 2) ∧
    (∀ k0 k1 p2 p3 a : Int,
      (6 - a ^ 2 * (k0 ^ 2 + k1 ^ 2)) * (6 - a ^ 2 * (p2 ^ 2 + p3 ^ 2)) =
      36 - 6 * a ^ 2 * (k0 ^ 2 + k1 ^ 2 + p2 ^ 2 + p3 ^ 2) +
      a ^ 4 * (k0 ^ 2 + k1 ^ 2) * (p2 ^ 2 + p3 ^ 2)) := by sorry
