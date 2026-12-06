-- Prove2me | solution 1 for PositivityTheory.Mix.Adapt.adapted_frame_mul_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:52:15.176664+00:00
-- url     : https://prove2.me/submissions/2ae04d31-74fb-4de4-84dc-2ca23bcb0b5e

import Definitions.hex_66.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptC
import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
import Theorems.hex_cf.hex_8d.Thm_PositivityTheory_Mix_Adapt_dec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n n₁ d : ℕ} {H : Plane E n n₁}
omit [NumberField E]
theorem frame_alt (z : Fin d → AE F E) : incM F (frame H) * what₂ (0 : Matrix (Fin n₁) (Fin d) (AE F E)) z 0 = Matrix.vecMulVec (incV F H.x) z := by
  have hz {R : Type} (m : Matrix (Fin n₁) (Fin d) R) (a b : Fin d → R) : what₂ m a b (.inr 0) = a := rfl
  have ho {R : Type} (m : Matrix (Fin n₁) (Fin d) R) (a b : Fin d → R) : what₂ m a b (.inr 1) = b := rfl
  have hsub {R : Type} (m : Matrix (Fin n₁) (Fin d) R) (a b : Fin d → R) : (what₂ m a b).submatrix .inl id = m := rfl
  rw [dec]; ext i l; simp [hz, ho, hsub, Matrix.vecMulVec_apply]
end PositivityTheory.Mix.Adapt
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.Mix PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n n₁ d : ℕ} {H : Plane E n n₁}
variable {A : Matrix (Fin n₁ ⊕ Fin 2) (Fin n) (AE F E)}
omit [NumberField E]
theorem solution (hA : A * incM F (frame H) = 1) (z : Fin d → AE F E) : A * Matrix.vecMulVec (incV F H.x) z = what₂ (0 : Matrix (Fin n₁) (Fin d) (AE F E)) z 0 := by
  rw [← frame_alt, ← Matrix.mul_assoc, hA, Matrix.one_mul]
