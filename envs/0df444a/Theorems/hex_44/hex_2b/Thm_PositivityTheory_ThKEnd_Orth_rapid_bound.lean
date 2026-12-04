-- Prove2me | Theorems.hex_44.hex_2b.Thm_PositivityTheory_ThKEnd_Orth_rapid_bound
-- name    : PositivityTheory.ThKEnd.Orth.rapid_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:48:14.33661+00:00
-- url     : https://prove2.me/theorems/442b6b1c-d126-5e00-ab44-0f8f3bf08dd1
-- title:
--   Orth: rapid bound
-- statement:
--   The Orth construction uses the rapid bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/RapidBound.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/RapidBound.lean#L55-L69

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_72.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_RapidBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}

theorem PositivityTheory.ThKEnd.Orth.rapid_bound {φ : UA σ W.J → ℂ} (hφ : IsRapid (Y := W) φ) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : UA σ W.J → ℝ) (A : ℝ), (∀ γ ∈ ratU σ W.J, ∀ h, T (γ * h) = T h) →
      (∀ h, T h ≤ A * (ht h : ℝ) ^ N) → ∀ h, ‖φ h‖ * T h ≤ max A 0 * K := by sorry
