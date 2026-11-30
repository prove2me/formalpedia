-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepBlock.minor_stepCols_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:11:09.878132+00:00
-- url     : https://prove2.me/submissions/1a2cdef9-66ad-4414-a827-60413dd29427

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
theorem _root_.solution {j : ℕ} (i : Fin N) (c : (i : ℕ) + 1 ≤ j) (T : Matrix (Fin N) (Fin N) ℂ) :
    minorIJ T (stepCols N j i) (stepCols N j i) = sd T (Seg (N - j) (N - j + ((i : ℕ) + 1))) := by
  rw [minor_eq_sd]
  exact sd_congr T fun a => by simp [stepCols, c]
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
