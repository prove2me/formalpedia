-- Prove2me | Theorems.hex_11.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_S7_isPsiFor_psiM
-- name    : ReciprocityTheory.ChartRestriction.DS.S7.isPsiFor_psiM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:51:33.992511+00:00
-- url     : https://prove2.me/theorems/11d8fa5b-ae81-5296-baa9-70f978f5757d
-- title:
--   S7: is Psi For psi M
-- statement:
--   The S7 construction uses the is Psi For psi M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/PsiFor.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/PsiFor.lean#L12-L18

import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_78.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_Integr
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7

theorem ReciprocityTheory.ChartRestriction.DS.S7.isPsiFor_psiM {n : ℕ} (ε : Fin n → Bool) (lam : Fin n → ℝ) (h : ℝ) (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ)
    (hlam : IsHCParam lam) (hμ : IsMu lam μ) (hh : GapAtLeast ε lam h) (hq : 1 ≤ q0 ε) (h8 : 8 * (n : ℝ) * q0 ε < h) :
    IsPsiFor ε lam T (PsiM T μ) ∧ ContinuousOn (PsiM T μ) (UJset ε) := by sorry
