-- Prove2me | Theorems.hex_3f.hex_7d.Thm_PositivityTheory_Xgp_c_sqsys_locRe_val
-- name    : PositivityTheory.Xgp.c_sqsys.locRe_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:17:46.541237+00:00
-- url     : https://prove2.me/theorems/3f7d8c4f-c4f4-5033-bcd0-2bb8bdf0232b
-- title:
--   c sqsys: loc Re val
-- statement:
--   The c sqsys construction uses the loc Re val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsOpenHoloPreimage.lean#L294-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsOpenHoloPreimage.lean#L294-L308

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

theorem PositivityTheory.Xgp.c_sqsys.locRe_val {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {x : X} {K₂ : Type} [Fintype K₂]
    {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)] {Ω₂ : Type} [Field Ω₂] {x₂ : (Σ k, ι₂ k) → Ω₂} {W : Set X} (hW : IsOpen W)
    (hx : x ∈ W) {Z : X → (Σ k, ι₂ k) → ℂ} (hZ : ∀ q, A.HoloOn W fun y => Z y q)
    (hm : ∀ y ∈ W, Z y ∈ mcPts (mCoordIdeal x₂)) {σ : Type} [Fintype σ] (s : σ → Ω₂)
    (hs : ∀ a, RegAt x₂ (mCoordIdeal (Z x)) (s a)) (Q : (σ → ℂ) → ℂ) (hQ : ∀ u, AnalyticAt ℂ Q u)
    (h0 : Q (fun a => valAt x₂ (s a) (Z x)) ≠ 0) : LocRe A x fun y => Real.log ‖Q fun a => valAt x₂ (s a) (Z y)‖ := by sorry
