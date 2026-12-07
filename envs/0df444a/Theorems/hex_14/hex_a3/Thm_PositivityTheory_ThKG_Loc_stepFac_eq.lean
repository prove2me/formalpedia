-- Prove2me | Theorems.hex_14.hex_a3.Thm_PositivityTheory_ThKG_Loc_stepFac_eq
-- name    : PositivityTheory.ThKG.Loc.stepFac_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:35.225405+00:00
-- url     : https://prove2.me/theorems/14a37612-278f-5006-a24a-1a964fbabc59
-- title:
--   Loc: step Fac eq
-- statement:
--   The Loc construction uses the step Fac eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean#L36-L42

import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {B : Base F E}

theorem PositivityTheory.ThKG.Loc.stepFac_eq {X : Chars F E} (h : X.T ⊆ B.P) (e₁ e₂ s : ℤˣ) (𝔟 𝔠) (z : ℤ) : stepFac B X e₁ e₂ s 𝔟 𝔠 z =
    ((idealVal X.ν 𝔟 ^ (e₁ : ℤ) * idealVal X.ν 𝔠 ^ (e₂ : ℤ) : ℂˣ) : ℂ) * ∏ v ∈ X.T, wT B X s z v := by sorry
