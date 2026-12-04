-- Prove2me | solution 1 for GlobalTheory.Mem.AnisoQuotient.norm_hform_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:15:33.732482+00:00
-- url     : https://prove2.me/submissions/5ed8d5a8-a1fa-4b8e-b758-9760d985ddb5

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient
variable {E I : Type} [Field E] [NumberField E] [Fintype I] {τ : I → (E →+* ℂ)}
omit [NumberField E]
namespace GlobalTheory.Mem.AnisoQuotient
theorem _root_.solution {n : ℕ} (J : Matrix (Fin n) (Fin n) (I → ℂ)) {x y : Fin n → I → ℂ} {R : ℝ}
    (hx : ∀ a, ‖x a‖ ≤ R) (hy : ∀ a, ‖y a‖ ≤ R) (hR : 0 ≤ R) :
    ‖Formalism.UG.hform (starRingEnd (I → ℂ)) J x y‖ ≤ (∑ a, ∑ b, ‖J a b‖) * R ^ 2 := by
  rw [Formalism.UG.hform, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
  rw [starRingEnd_apply, norm_star]
  calc ‖x a‖ * ‖J a b‖ * ‖y b‖ ≤ R * ‖J a b‖ * R := by gcongr; exacts [hx a, hy b]
    _ = _ := by ring
end GlobalTheory.Mem.AnisoQuotient
