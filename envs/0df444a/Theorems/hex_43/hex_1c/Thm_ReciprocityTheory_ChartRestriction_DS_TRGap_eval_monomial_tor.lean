-- Prove2me | Theorems.hex_43.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_eval_monomial_tor
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.eval_monomial_tor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:24:30.789014+00:00
-- url     : https://prove2.me/theorems/431cbfeb-d323-595e-9ebb-e71d66e5f152
-- title:
--   TRGap: eval monomial tor
-- statement:
--   The TRGap construction uses the eval monomial tor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean#L67-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/DiracSquareMemLayer.lean#L67-L100

import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_1f.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_DiracSquareMemLayer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.eval_monomial_tor (θ : Fin n → ℝ) (h : Matrix (Fin n) (Fin n) ℂ) (m : EntIdx n →₀ ℕ) :
    eval (entVar (star (dTor θ) * h)) (monomial m 1) =
      Complex.exp (((∑ a, wtM m a * θ a : ℝ) : ℂ) * Complex.I) * eval (entVar h) (monomial m 1) := by sorry
