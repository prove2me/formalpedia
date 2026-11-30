-- Prove2me | Theorems.hex_45.hex_5c.Thm_GlobalTheory_RatRed_lunit_integral
-- name    : GlobalTheory.RatRed.lunit_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:38:11.570028+00:00
-- url     : https://prove2.me/theorems/455c1337-4855-49b9-8ddb-63ba4dc23d70
-- title:
--   Rat Red: lunit integral
-- statement:
--   The Rat Red construction uses the lunit integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvolutionNormClassRemoveRationalFactor.lean#L76-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvolutionNormClassRemoveRationalFactor.lean#L76-L90

import Mathlib
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvolutionNormClassRemoveRationalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RatRed

theorem GlobalTheory.RatRed.lunit_integral {E : Type} [CommRing E] [Algebra ℚ E] {ℓ : ℕ} (hℓ : ℓ.Prime) {r : ℚ}
    (hr : LUnit ℓ r) {d : ℕ} (hd : ¬ ℓ ∣ d) {x y : E} (hx : IsIntegral ℤ ((d : E) * x))
    (hy : IsIntegral ℤ ((d : E) * y)) :
    ∃ d' : ℕ, ¬ ℓ ∣ d' ∧ IsIntegral ℤ ((d' : E) * (algebraMap ℚ E r * x)) ∧
      IsIntegral ℤ ((d' : E) * (algebraMap ℚ E r⁻¹ * y)) := by sorry
