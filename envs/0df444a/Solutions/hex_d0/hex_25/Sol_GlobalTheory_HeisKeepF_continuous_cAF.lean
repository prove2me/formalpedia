-- Prove2me | solution 1 for GlobalTheory.HeisKeepF.continuous_cAF
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T17:36:28.702056+00:00
-- url     : https://prove2.me/submissions/06e9ff4c-ad51-4ad0-be97-c395e55144e9

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_ea.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtOfContinuousRealToComplexExponential
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_20.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFPreservesIsThetaFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory
open GlobalTheory GlobalTheory.HeisKeepF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.HeisKeepF.modTopAEF
attribute [local instance] GlobalTheory.HeisKeepF.topRingAEF
theorem solution (σ : E →ₐ[F] E) : Continuous (cAF σ : AEF F E → AEF F E) := by
  have hc : ∀ (c : AF F) (z : AEF F E), cAF σ (c • z) = c • cAF σ z := by
    intro c z
    have h1 : cAF σ (algebraMap (AF F) (AEF F E) c) = algebraMap (AF F) (AEF F E) c := by
      show Algebra.TensorProduct.map (AlgHom.id F (AF F)) σ (algebraMap (AF F) (AEF F E) c) = _
      rw [Algebra.TensorProduct.algebraMap_apply]
      simp
    rw [Algebra.smul_def, map_mul, h1, ← Algebra.smul_def]
  let f : AEF F E →ₗ[AF F] AEF F E :=
    { toFun := cAF σ
      map_add' := map_add (cAF σ)
      map_smul' := hc }
  have h1 : IsModuleTopology (AF F) (AEF F E) := ⟨rfl⟩
  exact IsModuleTopology.continuous_of_linearMap f
