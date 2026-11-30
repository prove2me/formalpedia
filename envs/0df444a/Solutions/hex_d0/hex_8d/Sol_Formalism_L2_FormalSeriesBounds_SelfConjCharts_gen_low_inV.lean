-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_low_inV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:15:13.082049+00:00
-- url     : https://prove2.me/submissions/66d823ad-c64c-469c-bb80-9f2107e5db6d

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_ee.hex_96.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_mm_zero
import Theorems.hex_94.hex_d6.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_mm_pw
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.SelfConjCharts
theorem _root_.solution {N : ℕ} (hN : 0 < N) {f : PowerSeries C} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : V.MM (PowerSeries.coeff 1 f)) :
    GenLow V N (inV 0 (PowerSeries.subst ((PowerSeries.X : PowerSeries C) ^ N) f)) := by
  intro μ hμ
  unfold inV
  rw [PowerSeries.coeff_subst_single]
  split_ifs
  · exact gen_mm_pw hN hf0 hf1 _ hμ
  · exact gen_mm_zero
end Formalism.L2.FormalSeriesBounds.SelfConjCharts
