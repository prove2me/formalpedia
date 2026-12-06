-- Prove2me | solution 1 for GlobalTheory.DetScale.integral_comp_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:48:05.388253+00:00
-- url     : https://prove2.me/submissions/8605b7dd-b36d-4068-bf2a-c363bb9e75dd

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_7f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompLinearMapMatrixNonarchLocalField
import Theorems.hex_61.hex_c2.Thm_GlobalTheory_DetScale_integral_comp_linearEquiv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open MeasureTheory
open scoped NNReal Pointwise
open GlobalTheory GlobalTheory.DetScale
namespace GlobalTheory.DetScale
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (a b : ℕ) (L : Matrix (Fin a) (Fin b) F →ₗ[F] Matrix (Fin a) (Fin b) F) (hL : LinearMap.det L ≠ 0)
    (φ : Matrix (Fin a) (Fin b) F → ℂ) (μ : @MeasureTheory.Measure (Matrix (Fin a) (Fin b) F) (borel _)),
    @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
    ∫ x, φ (L x) ∂μ = ((((MeasureTheory.distribHaarChar F (Units.mk0 _ hL) : NNReal) : ℝ) : ℂ))⁻¹ * ∫ x, φ x ∂μ := by
  intro F _ _ _ _ a b L hL φ μ hμ
  letI : MeasurableSpace (Matrix (Fin a) (Fin b) F) := borel _
  haveI : BorelSpace (Matrix (Fin a) (Fin b) F) := ⟨rfl⟩
  haveI : IsModuleTopology F (Matrix (Fin a) (Fin b) F) :=
    show IsModuleTopology F (Fin a → Fin b → F) from inferInstance
  let Le := LinearMap.equivOfDetNeZero L hL
  have hdet : LinearEquiv.det Le = Units.mk0 _ hL := by
    ext
    rw [LinearEquiv.coe_det, Units.val_mk0]
    rfl
  have h := integral_comp_linearEquiv (k := F) μ Le φ
  rw [hdet] at h
  exact h
end GlobalTheory.DetScale
