-- Prove2me | Theorems.hex_2c.hex_1e.Thm_PositivityTheory_ThKEst_FourInj_eq_zero
-- name    : PositivityTheory.ThKEst.FourInj.eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:05.675756+00:00
-- url     : https://prove2.me/theorems/2c1ed228-2b72-5ff6-9d4c-d11531fe1edd
-- title:
--   Four Inj: eq zero
-- statement:
--   The Four Inj construction uses the eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FourierInj.lean#L123-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FourierInj.lean#L123-L152

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_0f.hex_cc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInjA
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_d6.hex_21.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels BoundedContinuousFunction
open PositivityTheory.ThKEst.FourInj
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKEst.FourInj.eq_zero {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (μ : Measure (κ → AF F)) [μ.IsAddHaarMeasure]
    {H : (κ → AF F) → ℂ} (hc : Continuous H) (hi : Integrable H μ) (h0 : ∀ y, ∫ u, ψ (u ⬝ᵥ y) * H u ∂μ = 0) :
    H = 0 := by sorry
