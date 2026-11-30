-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.tailEnergyBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:03:00.882837+00:00
-- url     : https://prove2.me/submissions/08d87a9f-2858-467d-bcbd-af46bf238888

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_a8.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompChartEventuallyEq
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Theorems.hex_06.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailTelescope
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_83.hex_3b.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_lintegral_rW_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open ReciprocityTheory.AnForm.P.TailBoundAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : EnergyBoundStatement := by
  intro e X _ _ _ _ _ A Θ L s n m W hΘ hΘp hL hs hsnc hle
  obtain ⟨K, hK⟩ := tailTelescope A Θ L s m W hΘ hΘp hL hs hsnc
  refine ⟨|Real.exp 1 * mInt A Θ (fun _ => 1) - 2 * mInt A Θ (logNormSec L s)| + 2 * |K|,
    fun M v hM hv hvp hvb => ?_⟩
  have hvpot : ∀ i, IsPotential A (Θ i + LocPot.ofFun (v i)) :=
    fun i => isPotentialAdd A _ _ (hΘ i) (isPotential_ofFun A _ (hv i))
  refine (TailBoundAlt.lintegral_rW_le A _ L s m W hvpot hvp hL hs hsnc hle).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [massIndep A Θ v hΘ hv]
  have h1 := hK M v hM hv hvp hvb
  have hb := le_abs_self (Real.exp 1 * mInt A Θ (fun _ => 1) - 2 * mInt A Θ (logNormSec L s))
  have hb0 := abs_nonneg (Real.exp 1 * mInt A Θ (fun _ => 1) - 2 * mInt A Θ (logNormSec L s))
  have h2 := mul_nonneg hb0 hM
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self K) (by linarith : (0 : ℝ) ≤ M + 1)
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Giv
