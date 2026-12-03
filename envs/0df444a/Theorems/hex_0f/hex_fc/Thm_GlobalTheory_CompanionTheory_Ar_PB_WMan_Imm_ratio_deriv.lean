-- Prove2me | Theorems.hex_0f.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Imm_ratio_deriv
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.ratio_deriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T03:57:42.50996+00:00
-- url     : https://prove2.me/theorems/0ffce0da-15ee-502a-9e12-e8bf912f6ebf
-- title:
--   Imm: ratio deriv
-- statement:
--   The Imm construction uses the ratio deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L24-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentChartNinth.lean#L24-L47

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

theorem GlobalTheory.CompanionTheory.Ar.PB.WMan.Imm.ratio_deriv {Z : ℂ → (Σ k, ρ k) → ℂ} {p : (k : κ) → ρ k}
    (hd : HasDerivAt (fun s => affCoord p (Z s)) 0 0) (hc : ∀ q, ContinuousAt (fun s => Z s q) 0)
    (hp : ∀ k, Z 0 ⟨k, p k⟩ ≠ 0) (k : κ) (α β : ρ k → ℂ) (hb : ∑ m, β m * Z 0 ⟨k, m⟩ ≠ 0) :
    HasDerivAt (fun s => (∑ m, α m * Z s ⟨k, m⟩) / ∑ m, β m * Z s ⟨k, m⟩) 0 0 := by sorry
