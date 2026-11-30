-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.exists_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:06:16.89238+00:00
-- url     : https://prove2.me/submissions/315ac9f6-ac0e-480a-ad43-33522a819289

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
import Theorems.hex_a3.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_blk_stepOf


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
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution (M : FlagModel y Ψ N j) {F : FrameData ι Ψ N M.Ω M.blk} {z : (Σ k, ι k) → ℂ}
    {h : Ψ → Matrix (Fin N) (Fin N) ℂ} (H : M.IsFlagOf F z h) :
    ∃ z₁, SameOrbit z₁ z ∧ basePart M.blk z₁ = basePart M.blk z ∧ ∀ p, M.ExactAt F p z₁ (h p.1) := by
  have key : ∀ k, ∃ c : ℂ, c ≠ 0 ∧ ((∀ p, M.blk p ≠ some k) → c = 1) ∧ ∀ p, M.blk p = some k → ∀ m,
      c * z ⟨k, m⟩ = ∑ I, valAt M.x (F.u ⟨k, m⟩ I) (basePart M.blk z) * minorIJ (h p.1) I (stepCols N j p.2) := by
    intro k
    by_cases hk : ∀ p, M.blk p ≠ some k
    · exact ⟨1, one_ne_zero, fun _ => rfl, fun p hp => absurd hp (hk p)⟩
    · obtain ⟨a, ha, e⟩ := H.2.2 _ k (blk_stepOf M k hk)
      refine ⟨a⁻¹, inv_ne_zero ha, fun h => absurd h hk, fun p hp m => ?_⟩
      rw [M.blk_inj _ _ k hp (blk_stepOf M k hk), e m, inv_mul_cancel_left₀ ha]
  choose c hc hb hs using key
  have eb : basePart M.blk (fun q => c q.1 * z q) = basePart M.blk z := funext fun q => by
    show c q.1.1 * _ = _
    rw [hb _ q.1.2, one_mul]
    rfl
  exact ⟨_, ⟨c, hc, rfl⟩, eb, fun p => ⟨by rw [eb]; exact H.1, fun k hk m => by rw [eb]; exact hs k p hk m⟩⟩
end PositivityTheory.Xgp.c_sqsys
