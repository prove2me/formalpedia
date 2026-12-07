-- Prove2me | Theorems.hex_08.hex_5c.Thm_PositivityTheory_ThKG_Loc_Bump_sy_vec
-- name    : PositivityTheory.ThKG.Loc.Bump.sy_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:47:01.552703+00:00
-- url     : https://prove2.me/theorems/085c009a-df2b-5dd5-81f9-59de3848b06f
-- title:
--   Bump: sy vec
-- statement:
--   The Bump construction uses the sy vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SlicePol.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SlicePol.lean#L82-L94

import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_f9.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SlicePol
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF GlobalTheory.RealLift GlobalTheory.FockAlg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
variable {ε ε' : AE F E} {x y : Fin n → AE F E} {x' y' : Fin d → AE F E} {ι : Matrix (Fin n) (Fin n₁) (AE F E)}
  {ι' : Matrix (Fin d) (Fin d₁) (AE F E)}

theorem PositivityTheory.ThKG.Loc.Bump.sy_vec (M : Model σ X W) (c : AE F E) (a : Fin n → AE F E) (b : Fin d → AE F E)
    (h : (∀ z, PositivityTheory.Mix.bf (cA σ).toRingHom (incM F X.J) a (ι *ᵥ z) = 0) ∨ ∀ z, PositivityTheory.Mix.bf (cA σ).toRingHom (incM F W.J) b (ι' *ᵥ z) = 0)
    (w : Matrix (Fin n₁) (Fin d₁) (AE F E)) : sy σ X W (c • Matrix.vecMulVec a b) (ι * w * ι'ᵀ) = 0 := by sorry
