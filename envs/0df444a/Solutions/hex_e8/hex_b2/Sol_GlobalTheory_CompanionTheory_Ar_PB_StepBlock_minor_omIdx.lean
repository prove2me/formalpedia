-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepBlock.minor_omIdx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:09:33.069171+00:00
-- url     : https://prove2.me/submissions/d9e69933-1e73-4b55-bdcb-0803d4990f7b

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Theorems.hex_17.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sd_congr
import Theorems.hex_59.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_minor_eq_sd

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepBlock
theorem _root_.solution (j : ℕ) (T : Matrix (Fin N) (Fin N) ℂ) :
    minorIJ T (omIdx N j) (omIdx N j) = sd T (Lt (N - j)) := by
  rw [minor_eq_sd]
  exact sd_congr T fun a => by simp [omIdx]
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
