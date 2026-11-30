-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepBlock.sd_conj_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:22:11.956852+00:00
-- url     : https://prove2.me/submissions/ec343121-3404-42f5-af05-8c83a1ddb5db

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
import Theorems.hex_76.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_sub_conj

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
theorem _root_.solution (h G : Matrix (Fin N) (Fin N) ℂ) (Q : Fin N → Prop) [DecidablePred Q]
    (hh : ∀ a b, ¬ Q a → Q b → h a b = 0) :
    (sd (hᴴ * G * h) Q).re = ‖sd h Q‖ ^ 2 * (sd G Q).re := by
  have e : sd (hᴴ * G * h) Q = ((‖sd h Q‖ ^ 2 : ℝ) : ℂ) * sd G Q := by
    unfold sd
    rw [sub_conj h G Q hh, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    have := Complex.conj_mul' (sq h Q).det
    push_cast
    rw [← this]
    simp only [Complex.star_def]
    ring
  rw [e, Complex.re_ofReal_mul]
end GlobalTheory.CompanionTheory.Ar.PB.StepBlock
