-- Prove2me | Theorems.hex_19.hex_c6.Thm_GlobalTheory_MixedLagrXW_orth_pieces
-- name    : GlobalTheory.MixedLagrXW.orth_pieces
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:29.045776+00:00
-- url     : https://prove2.me/theorems/19c6202a-5ef3-52dc-943a-d97b86496535
-- title:
--   Mixed Lagr XW: orth pieces
-- statement:
--   The Mixed Lagr XW construction uses the orth pieces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L194-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L194-L235

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlane
import Definitions.hex_ca.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairAdaptedPlanes
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrXW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {H : Plane E n n₁} {H' : Plane E d d₁} {j₀ j₁ i₀ i₁ : ℕ}

theorem GlobalTheory.MixedLagrXW.orth_pieces (M : Model σ X W) (M₁ : Model σ X₁ W₁) (hH : H.IsAdapted σ B X X₁ j₀ j₁)
    (hH' : H'.IsAdapted σ B W W₁ i₀ i₁) (y y' : Fin n → AE F E) (z₂ z₂' : Fin d₁ → AE F E)
    (z z' : Matrix (Fin n₁) (Fin d₁) (AE F E)) :
    (M.co.e (Matrix.vecMulVec y (incV F H'.x))).1 ⬝ᵥ
        (M.co.e (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂) + incM F H.ι * z * (incM F H'.ι)ᵀ)).2 -
      (M.co.e (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂) + incM F H.ι * z * (incM F H'.ι)ᵀ)).1 ⬝ᵥ
        (M.co.e (Matrix.vecMulVec y (incV F H'.x))).2 = 0 ∧
    (M.co.e (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂))).1 ⬝ᵥ (M.co.e (incM F H.ι * z * (incM F H'.ι)ᵀ)).2 -
      (M.co.e (incM F H.ι * z * (incM F H'.ι)ᵀ)).1 ⬝ᵥ (M.co.e (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂))).2 = 0 ∧
    ((M₁.co.e z).1 = 0 → (M₁.co.e z').1 = 0 →
      (M.co.e (Matrix.vecMulVec y (incV F H'.x) + Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂) +
          incM F H.ι * z * (incM F H'.ι)ᵀ)).1 ⬝ᵥ
        (M.co.e (Matrix.vecMulVec y' (incV F H'.x) + Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂') +
          incM F H.ι * z' * (incM F H'.ι)ᵀ)).2 =
      (M.co.e (Matrix.vecMulVec y' (incV F H'.x) + Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂') +
          incM F H.ι * z' * (incM F H'.ι)ᵀ)).1 ⬝ᵥ
        (M.co.e (Matrix.vecMulVec y (incV F H'.x) + Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂) +
          incM F H.ι * z * (incM F H'.ι)ᵀ)).2) := by sorry
