-- Prove2me | solution 1 for GlobalTheory.T.exists_im_gt_ne_zero_of_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:46:06.93255+00:00
-- url     : https://prove2.me/submissions/349ec41d-daba-4e12-aeb0-dd191c8fa303

import Mathlib
import Definitions.hex_ee.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHasSumNeZero
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_1d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHasSumNeZeroStatement
import Theorems.hex_00.hex_89.Thm_GlobalTheory_fn_hasSum_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (C : ℝ) (φ : ℂ → ℂ) (h : HahnSeries ℚ Ω), Den h → h ≠ 0 → HS ε C φ h → ∃ C' : ℝ, ∀ z : ℂ, C' < z.im → φ z ≠ 0 := by
  first | exact @GlobalTheory.fn_hasSum_ne_zero | exact GlobalTheory.fn_hasSum_ne_zero | (intros; apply GlobalTheory.fn_hasSum_ne_zero <;> assumption)
end _root_.GlobalTheory.T
