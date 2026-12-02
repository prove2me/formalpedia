-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2.analyticEndSel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:52:28.990304+00:00
-- url     : https://prove2.me/submissions/e73f1f29-586a-4bd2-892c-7f5bb567909a

import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Mathlib
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_5b.hex_50.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SizeEstimates
import Definitions.hex_8a.hex_99.Def_Formalism_GL3MeanSquares_ZeroFreeRegionGl2PrimeChoiceResults
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Definitions.hex_a2.hex_ad.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_NoExceptionalOfNoRealZero
import Definitions.hex_f1.hex_08.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimePairOfBoxAndWeakMeanSquareHypotheses
import Definitions.hex_26.hex_fa.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountOfZeroDensity
import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Theorems.hex_0f.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_prop_2_5_eq
import Theorems.hex_8a.hex_2b.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_hostAn
import Theorems.hex_66.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_analytic_conclusion_of_prop_2_5
import Theorems.hex_e7.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_sel_spec
import Theorems.hex_ac.hex_a0.Thm_Formalism_HermitianLattices_WeakMeanSquareEstimates_prime_pair_of_box_and_weak_mean_square_hypotheses
import Theorems.hex_6d.hex_16.Thm_Formalism_LFunctionChainParameters_LBr2_proposition_at_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.MergeGL2
open Formalism.LFunctionChainParameters Formalism.HermitianLattices
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2
theorem _root_.solution : AnalyticEndSel := by
  obtain ⟨c', hc', hH⟩ := hostAn
  refine ⟨c', hc', fun ε A C₂ C₂' x₂ C₄ x₄ hε hε1 hA hC₂ hC₄ h1 h2 h3 => ?_⟩
  obtain ⟨xa, hxa⟩ := WeakMeanSquareEstimates.prime_pair_of_box_and_weak_mean_square_hypotheses ε C₂ C₂' x₂ C₄ x₄ hε hε1 hC₂ hC₄ h1 h2 h3
  obtain ⟨xb, hxb⟩ := analytic_conclusion_of_prop_2_5 hH ε A hε hA
  refine ⟨max xa xb, fun x hx => ?_⟩
  have hP : LBr2.ExistsSplitGoodPrimePair ε C₂' x := prop_2_5_eq ▸ hxa x (le_trans (le_max_left _ _) hx)
  obtain ⟨q, d, iq, id, hqd⟩ := (LBr2.proposition_at_iff ε C₂' x).1 hP
  have hE : FiltrationCocycleLiftCriterion.QDExists ε C₂' x := ⟨q, d, iq, id, hqd⟩
  obtain ⟨jq, jd, hsel⟩ := sel_spec hE
  exact ⟨hE, jq, jd, hxb x (le_trans (le_max_right _ _) hx) C₂' _ _ hsel⟩
end Formalism.L2.GlobalTheoryTheory.MergeGL2
