-- Prove2me | Theorems.hex_43.hex_d5.Thm_GlobalTheory_MixedLagrXW_sCB
-- name    : GlobalTheory.MixedLagrXW.sCB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:02:38.255421+00:00
-- url     : https://prove2.me/theorems/43d552bf-a1e4-5d0e-8e27-3569c71deeef
-- title:
--   Mixed Lagr XW: s CB
-- statement:
--   The Mixed Lagr XW construction uses the s CB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L137-L140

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
open GlobalTheory.MixedLagrX

theorem GlobalTheory.MixedLagrXW.sCB (hH : H.IsAdapted σ B X X₁ j₀ j₁) (z : Matrix (Fin n₁) (Fin d₁) (AE F E)) (z₂' : Fin d₁ → AE F E) :
    sy σ X W (incM F H.ι * z * (incM F H'.ι)ᵀ) (Matrix.vecMulVec (incV F H.x) (incM F H'.ι *ᵥ z₂')) = 0 := by sorry
