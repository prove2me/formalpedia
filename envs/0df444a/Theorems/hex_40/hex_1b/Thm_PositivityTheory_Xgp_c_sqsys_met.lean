-- Prove2me | Theorems.hex_40.hex_1b.Thm_PositivityTheory_Xgp_c_sqsys_met
-- name    : PositivityTheory.Xgp.c_sqsys.met
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:17:44.835297+00:00
-- url     : https://prove2.me/theorems/401b67a3-1382-5db0-8887-2cc760c78dde
-- title:
--   c sqsys: met
-- statement:
--   The c sqsys construction uses the met property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsOpenHoloPreimage.lean#L206-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsOpenHoloPreimage.lean#L206-L274

import Mathlib
import Definitions.hex_ab.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesValueAtPoint
import Definitions.hex_52.hex_36.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirst
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c6.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SamePotBlock
import Definitions.hex_ad.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSecondStatement
import Definitions.hex_54.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPointStatement
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_0d.hex_90.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsOpenHoloPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
variable {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j}
variable {n d : ℕ} {BM : BaseMetric M n} {FA : FlagAn BM d} {Cv : FlagCover M' M}

theorem PositivityTheory.Xgp.c_sqsys.met (CR : CovReal FA Cv) {z : (Σ k, ι' k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y'))
    {F' : FrameData ι' Ψ N M'.Ω M'.blk} {F : FrameData ι Ψ N M.Ω M.blk} (hF' : M'.IsFrame F') (hF : M.IsFrame F)
    (hg' : M'.GoodAt F' (mCoordIdeal (basePart M'.blk z)))
    (hg : M.GoodAt F (mCoordIdeal (basePart M'.blk z ∘ Cv.v))) (p : Ψ × Fin N) :
    Real.log ((CR.Re.ref p).h z) = Real.log ((fsHerm ι (M.dy p)).h (img Cv F' F z)) +
      ∑ kb, (M.b p kb : ℝ) * Real.log ‖(basePart M'.blk z ∘ Cv.v) ⟨kb, F.c kb⟩‖ -
      ∑ kb, (M'.b p kb : ℝ) * Real.log ‖basePart M'.blk z ⟨kb, F'.c kb⟩‖ +
      (M.blk p).elim (Real.log ‖valAt M.x (F.υ p) (basePart M'.blk z ∘ Cv.v)‖) (fun _ => 0) -
      (M'.blk p).elim (Real.log ‖valAt M'.x (F'.υ p) (basePart M'.blk z)‖) (fun _ => 0) +
      Real.log ‖detFac j p.2 (Cv.trans F' F (basePart M'.blk z) p.1)‖ := by sorry
