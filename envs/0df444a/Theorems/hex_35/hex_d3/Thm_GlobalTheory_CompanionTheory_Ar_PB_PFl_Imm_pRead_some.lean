-- Prove2me | Theorems.hex_35.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_PB_PFl_Imm_pRead_some
-- name    : GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm.pRead_some
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T04:03:50.43815+00:00
-- url     : https://prove2.me/theorems/35d348eb-2d0a-5a60-8962-dab8f9a753a6
-- title:
--   Imm: p Read some
-- statement:
--   The Imm construction uses the p Read some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartImmersion.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ChartImmersion.lean#L73-L82

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_77.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UpVApply
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_aa.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalResolutionOpenStatement
import Definitions.hex_b8.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameDataLocalIntegrabilityStatement
import Definitions.hex_e5.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PMatStepColsEntryStatement
import Definitions.hex_2b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJLowerUniSwapStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
import Definitions.hex_3a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartImmersion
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
open GlobalTheory.CompanionTheory.Ar.PB.PFl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.PFl GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm
open GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
  {Kk : Type} [Fintype Kk] {ιk : Kk → Type} [∀ k, Fintype (ιk k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.PFl.Imm.pRead_some (M : FlagModel y Ψ N j) (F : FrameData ι Ψ N M.Ω M.blk) (keep : Ψ × Fin N → Prop)
    (zb : (Σ k, baseIdx ι M.blk k) → ℂ) (h : Ψ → Matrix (Fin N) (Fin N) ℂ) (z : (Σ k, ι k) → ℂ) {τ : Ψ} (a : Fin N)
    {b : Fin N} {k : K} (hk : M.blk (τ, pStep j keep τ b) = some k) :
    pRead M F keep zb h z τ a b =
      twMinor M F zb (pStep j keep τ b) k (h τ)⁻¹ z (insert a ((stepCols N j (pStep j keep τ b)).erase b)) /
        (pSgn (stepCols N j (pStep j keep τ b)) a b *
          twMinor M F zb (pStep j keep τ b) k (h τ)⁻¹ z (stepCols N j (pStep j keep τ b))) := by sorry
