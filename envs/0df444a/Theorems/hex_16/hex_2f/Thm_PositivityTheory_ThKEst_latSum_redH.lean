-- Prove2me | Theorems.hex_16.hex_2f.Thm_PositivityTheory_ThKEst_latSum_redH
-- name    : PositivityTheory.ThKEst.latSum_redH
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:56.353202+00:00
-- url     : https://prove2.me/theorems/162fbe0c-bd82-518b-b12f-a92c8fe1bbfb
-- title:
--   Th KEst: lat Sum red H
-- statement:
--   The Th KEst construction uses the lat Sum red H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LatSumRedH.lean#L40-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LatSumRedH.lean#L40-L70

import Definitions.hex_02.hex_42.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HodgeTateFromSandwich
import Definitions.hex_0f.hex_bf.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatSumRedH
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
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKEst.latSum_redH (hT : GrpTop) (hS : SiegelAll) (hI : LatInv) (hK : LatCpt) (hA : LatArch) (hc : IsCMExt F E σ)
    (τ : ∀ w : InfinitePlace F, EmbOver E w) {n d : ℕ} {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin d) (Fin d) E}
    (hJ : EpsHerm σ J) (hJ' : EpsHerm σ J') (N : ℕ) :
    ∃ k : ℕ, ∀ C, IsCompact C → ∃ (C' : Set (Ten F E n d)) (K : ℝ), IsCompact C' ∧ 0 ≤ K ∧ ∀ (g : UA σ J) (h : UA σ J'),
      latSum τ C N Set.univ g h ≤ ENNReal.ofReal ((K * (ht h : ℝ) ^ k) ^ 2) * latSum τ C' N Set.univ g (1 : UA σ J') := by sorry
