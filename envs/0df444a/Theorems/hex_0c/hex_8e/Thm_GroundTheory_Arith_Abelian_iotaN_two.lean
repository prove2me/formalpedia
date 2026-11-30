-- Prove2me | Theorems.hex_0c.hex_8e.Thm_GroundTheory_Arith_Abelian_iotaN_two
-- name    : GroundTheory.Arith.Abelian.iotaN_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:21.418786+00:00
-- url     : https://prove2.me/theorems/0c8ed1fa-0cdf-5804-88d2-e8e6551b90a2
-- title:
--   Abelian: iota N two
-- statement:
--   The Abelian construction uses the iota N two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L43-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L43-L194

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing

theorem GroundTheory.Arith.Abelian.iotaN_two {n : ℕ} {τ aP bP aR bR : ℕ∞} (hτ : 1 ≤ τ)
    (cP : (aP = bP ∧ 2 * aP = n) ∨ (aP ≠ bP ∧ min aP bP = τ))
    (cR : (aR = bR ∧ 2 * aR = n) ∨ (aR ≠ bR ∧ min aR bR = τ))
    (sP : aP ≠ bP → (3 * τ < n → aP + bP = 3 * τ) ∧ (n < 3 * τ → aP + bP = n))
    (sR : aR ≠ bR → (3 * τ < n → aR + bR = 3 * τ) ∧ (n < 3 * τ → aR + bR = n))
    (hα : (3 * τ < n → aP + aR = 3 * τ) ∧ (n < 3 * τ → aP + aR = n) ∧ (3 * τ = n → n ≤ aP + aR))
    (hβ : (3 * τ < n → bP + bR = 3 * τ) ∧ (n < 3 * τ → bP + bR = n) ∧ (3 * τ = n → n ≤ bP + bR)) :
    iotaN n aP bP + iotaN n aR bR = 0 := by sorry
