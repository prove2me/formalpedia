-- Prove2me | Theorems.hex_31.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_comp_zero
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.comp_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T03:57:47.175746+00:00
-- url     : https://prove2.me/theorems/31b32527-7e85-568c-bedf-7de3a13ffa78
-- title:
--   Imm: comp zero
-- statement:
--   The Imm construction uses the comp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L49-L62

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_f1.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourthStatement
import Definitions.hex_03.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartNinth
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm
variable {κ : Type} [Fintype κ] {ρ : κ → Type} [∀ k, Fintype (ρ k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.comp_zero {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {A A' : Type} [Fintype A] [Fintype A'] {T : E → A → ℂ} {B : E' → A' → ℂ} {W : E →L[ℂ] E'} {e : A' → A}
    (h : ∀ w q, T w (e q) = B (W w) q) {D : E →L[ℂ] A → ℂ} {w v : E} (hD : HasFDerivAt T D w)
    (hB : DifferentiableAt ℂ B (W w)) (hv : D v = 0) : fderiv ℂ B (W w) (W v) = 0 := by sorry
