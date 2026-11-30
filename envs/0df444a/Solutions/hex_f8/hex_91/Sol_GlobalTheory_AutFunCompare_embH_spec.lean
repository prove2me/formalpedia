-- Prove2me | solution 1 for GlobalTheory.AutFunCompare.embH_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:41.466028+00:00
-- url     : https://prove2.me/submissions/97a10d3b-7e44-4c00-a9ba-c2a96e7d8287

import Mathlib
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_82.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberFieldStatement
import Definitions.hex_09.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompactStatement
import Definitions.hex_38.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletionStatement
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubringStatement
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutFunCompare
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : CMData F E) (V : HSpace E)
namespace GlobalTheory.AutFunCompare
theorem _root_.solution (B A : HSpace E) (ι : B.V →ₗ[E] A.V) (hι : HSpace.IsIsomEmb B A ι) (R : Type) [CommRing R]
    [Algebra F R] (g' : HA R hc.sig B.gram) :
    (HA.mat _ _ _ (embH hc B A ι hι R g')).1 * (embMat B A ι).map (inclR (F := F) R) =
      (embMat B A ι).map (inclR (F := F) R) * (HA.mat _ _ _ g').1 ∧
    ∀ x : Fin A.rank → E, (cT (hc.sig : E →+* E) (embMat B A ι) * A.gram) *ᵥ x = 0 →
      (HA.mat _ _ _ (embH hc B A ι hι R g')).1 *ᵥ (fun i => inclR (F := F) R (x i)) =
        fun i => inclR (F := F) R (x i) := by
  have e : (HA.mat _ _ _ (embH hc B A ι hι R g')).1 = 1 + (embMat B A ι).map (inclR (F := F) R) *
    ((HA.mat _ _ _ g').1 - 1) * (projMat hc B A ι).map (inclR (F := F) R) := rfl
  have m3 : (projMat hc B A ι).map (inclR (F := F) R) * (embMat B A ι).map (inclR (F := F) R) = 1 := by
    rw [← Matrix.map_mul, projMat_embMat hc B A ι hι, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [e]
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_assoc, m3, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, add_sub_cancel]
  · have : ((projMat hc B A ι).map (inclR (F := F) R)) *ᵥ (fun i => inclR (F := F) R (x i)) = 0 := by
      funext i
      have h0 : (projMat hc B A ι) *ᵥ x = 0 := by
        rw [projMat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      have := RingHom.map_mulVec (inclR (F := F) R) (projMat hc B A ι) x i
      rw [h0, Pi.zero_apply, map_zero] at this
      exact this.symm
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero, add_zero]
end GlobalTheory.AutFunCompare
