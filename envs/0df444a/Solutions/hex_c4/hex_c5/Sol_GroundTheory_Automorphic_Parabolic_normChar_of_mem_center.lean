-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.normChar_of_mem_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:15:08.131922+00:00
-- url     : https://prove2.me/submissions/4294cf5f-b177-44fa-8967-a7cff89f3c92

import Mathlib
import Definitions.hex_51.hex_eb.Def_GroundTheory_AutomorphicForms_CuspidalSplittingCoeff
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
import Theorems.hex_5d.hex_6d.Thm_GroundTheory_Automorphic_Parabolic_scalarDet_of_mem_center
import Theorems.hex_7b.hex_6a.Thm_GroundTheory_Automorphic_Parabolic_normChar_one
import Theorems.hex_ce.hex_66.Thm_GroundTheory_Automorphic_Parabolic_map_pow_of_mem_center
import Theorems.hex_61.hex_68.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology ComplexConjugate
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
  {ω : GL (Fin n) F → ℂ}
variable (hωπ : HasCentralChar π ω) {v : V} (hv : v ≠ 0)
include hωπ hv
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {z : GL (Fin n) F} (hz : z ∈ Subgroup.center (GL (Fin n) F)) :
    normChar ω z = ‖ω z‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : z = 1 := Units.ext (Subsingleton.elim _ _)
    rw [h1, normChar_one hωπ hv, hωπ.one hv, norm_one]
  · unfold normChar
    rw [scalarDet_of_mem_center hz, map_pow_of_mem_center hωπ hv hz, norm_pow,
      Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']
end GroundTheory.Automorphic.Parabolic
