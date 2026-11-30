-- Prove2me | Theorems.hex_25.hex_00.Thm_ReciprocityTheory_MultiplicativeHeights_slice_abs_integral_le
-- name    : ReciprocityTheory.MultiplicativeHeights.slice_abs_integral_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:04:51.659418+00:00
-- url     : https://prove2.me/theorems/250037f1-98c4-4e49-ab8a-8702f1b834ac
-- title:
--   Multiplicative Heights: slice abs integral le
-- statement:
--   The Multiplicative Heights construction uses the slice abs integral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusMeanD.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusMeanD.lean#L11-L44

import Definitions.hex_bc.hex_99.Def_ReciprocityTheory_SemistableReduction_TorusMeanC
import Definitions.hex_80.hex_7f.Def_ReciprocityTheory_SemistableReduction_TorusMeanD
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

theorem ReciprocityTheory.MultiplicativeHeights.slice_abs_integral_le (f : MvPolynomial ι ℂ) (i : ι) (θ : ι → ℝ) :
    ∫ t, ‖tmLog f (update θ i t)‖ ∂unitIntervalMeasure ≤
      2 * posLog (∑ s ∈ f.support, ‖f.coeff s‖) +
        ∑ k ∈ Finset.range (f.support.sup (fun s => s i) + 1), |tmLog (coeffIn i k f) θ| := by sorry
