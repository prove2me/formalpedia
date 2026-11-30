-- Prove2me | Theorems.hex_26.hex_23.Thm_ReciprocityTheory_MultiplicativeHeights_exists_top_coeffIn
-- name    : ReciprocityTheory.MultiplicativeHeights.exists_top_coeffIn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:04:11.7833+00:00
-- url     : https://prove2.me/theorems/26239058-66a5-5ce4-bbaf-77dd1a7e5d8c
-- title:
--   Multiplicative Heights: exists top coeff In
-- statement:
--   The Multiplicative Heights construction uses the exists top coeff In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusMeanC.lean#L49-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusMeanC.lean#L49-L63

import Definitions.hex_9a.hex_64.Def_ReciprocityTheory_SemistableReduction_TorusMeanB
import Definitions.hex_bc.hex_99.Def_ReciprocityTheory_SemistableReduction_TorusMeanC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Real Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem ReciprocityTheory.MultiplicativeHeights.exists_top_coeffIn (i : ι) (f : MvPolynomial ι ℂ) (hf : f ≠ 0) :
    ∃ d, coeffIn i d f ≠ 0 ∧ ∀ k, d < k → coeffIn i k f = 0 := by sorry
