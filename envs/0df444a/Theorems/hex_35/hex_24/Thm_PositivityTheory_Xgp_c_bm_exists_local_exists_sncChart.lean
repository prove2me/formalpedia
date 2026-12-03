-- Prove2me | Theorems.hex_35.hex_24.Thm_PositivityTheory_Xgp_c_bm_exists_local_exists_sncChart
-- name    : PositivityTheory.Xgp.c_bm_exists_local.exists_sncChart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:18:32.724499+00:00
-- url     : https://prove2.me/theorems/3524c5f8-1e8d-569d-aac4-e8862d5b990a
-- title:
--   c bm exists local: exists snc Chart
-- statement:
--   The c bm exists local construction uses the exists snc Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticRecentre.lean#L196-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/AnalyticRecentre.lean#L196-L343

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Definitions.hex_5d.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BiholomorphicLiftSystem
import Definitions.hex_9b.hex_d8.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_AnalyticRecentre
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem PositivityTheory.Xgp.c_bm_exists_local.exists_sncChart {P : Ideal (MRing ι)} {n : ℕ} (R : AnLogRes P ⊤ n) (B : FinHolAtlas n R.X)
    (hAB : R.A.Compatible B) (k : Fin B.n) (w₀ : Fin n → ℂ) (hw₀ : w₀ ∈ (B.chart k).target)
    (Bd : Set ((Σ k, ι k) → ℂ)) (Z : Set R.X) (S : Finset (Fin n))
    (hS : ∀ y ∈ (B.chart k).target, ((B.chart k).symm y ∈ Z ↔ ∃ i ∈ S, y i = 0))
    (hZ : ∀ x₀, ∀ x ∈ R.U x₀, R.lift x₀ x ∈ Bd ↔ x ∈ Z) :
    ∃ (ρ : ℝ) (π : Equiv.Perm (Fin n)) (χ : SncChart P n Bd), 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      (∀ w ∈ Metric.ball w₀ ρ, w ∈ (B.chart k).target ∧ (B.chart k).symm w ∈ R.U ((B.chart k).symm w₀)) ∧
      (∀ t, χ.γ t = R.lift ((B.chart k).symm w₀) ((B.chart k).symm (recentre w₀ ρ π t))) ∧
      ∀ i : Fin n, (i : ℕ) < χ.a → π.symm i ∈ S ∧ w₀ (π.symm i) = 0 := by sorry
