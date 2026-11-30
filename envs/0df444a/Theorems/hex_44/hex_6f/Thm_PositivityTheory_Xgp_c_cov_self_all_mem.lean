-- Prove2me | Theorems.hex_44.hex_6f.Thm_PositivityTheory_Xgp_c_cov_self_all_mem
-- name    : PositivityTheory.Xgp.c_cov_self.all_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:30:01.49405+00:00
-- url     : https://prove2.me/theorems/446f4d89-eb53-51fa-8ddc-f23facdf36ea
-- title:
--   c cov self: all mem
-- statement:
--   The c cov self construction uses the all mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorSingle.lean#L245-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MinorSingle.lean#L245-L292

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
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
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_cov_self
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
variable {M} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
variable {zb : (Σ k, baseIdx ι M.blk k) → ℂ}

theorem PositivityTheory.Xgp.c_cov_self.all_mem (hz : zb ∈ mcPts (mCoordIdeal M.x)) (h₁ : M.IsFrame F₁) (h₂ : M.IsFrame F₂)
    (g₁ : M.GoodAt F₁ (mCoordIdeal zb)) (g₂ : M.GoodAt F₂ (mCoordIdeal zb)) (τ : Ψ) (a b : Fin N) :
    RegAt M.x (mCoordIdeal zb) (((F₁.T τ)⁻¹ * F₂.T τ) a b) := by sorry
