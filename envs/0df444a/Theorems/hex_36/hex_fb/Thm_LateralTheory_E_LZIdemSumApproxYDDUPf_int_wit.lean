-- Prove2me | Theorems.hex_36.hex_fb.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_int_wit
-- name    : LateralTheory.E.LZIdemSumApproxYDDUPf.int_wit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:25:28.94526+00:00
-- url     : https://prove2.me/theorems/36fbadc3-b97e-560f-82b9-72765f1f8cbb
-- title:
--   LZIdem Sum Approx YDDUPf: int wit
-- statement:
--   The LZIdem Sum Approx YDDUPf construction uses the int wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L81-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZIdemSumApproxYDDUPf.lean#L81-L115

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.LZIdemSumApproxYDDUPf.int_wit (t x : K) (hx : IsIntegral (Algebra.adjoin A {t}) x) :
    ∃ T : Set A, T.Finite ∧ ∀ (A' : Type) [CommRing A'] [Algebra A' K] (φ : A' →+* A),
      algebraMap A' K = (algebraMap A K).comp φ → T ⊆ Set.range φ →
      IsIntegral (Algebra.adjoin A' {t}) x := by sorry
