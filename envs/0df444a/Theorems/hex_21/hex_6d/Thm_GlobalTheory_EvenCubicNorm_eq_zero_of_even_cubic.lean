-- Prove2me | Theorems.hex_21.hex_6d.Thm_GlobalTheory_EvenCubicNorm_eq_zero_of_even_cubic
-- name    : GlobalTheory.EvenCubicNorm.eq_zero_of_even_cubic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:06:24.738337+00:00
-- url     : https://prove2.me/theorems/216d3cba-cc48-40a7-ab05-a62d522e37e1
-- title:
--   Even Cubic Norm: eq zero of even cubic
-- statement:
--   The Even Cubic Norm construction uses the eq zero of even cubic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicUnitMultipleFractionRing.lean#L8-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicUnitMultipleFractionRing.lean#L8-L54

import Mathlib
import Definitions.hex_38.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicUnitMultipleFractionRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.EvenCubicNorm
open Finset

theorem GlobalTheory.EvenCubicNorm.eq_zero_of_even_cubic {ι X G : Type*} [AddCommGroup X] [AddCommGroup G]
    (b : Module.Basis ι ℤ X) (f : X → G) (hev : ∀ a, f (-a) = f a)
    (hcub : ∀ a a' c, f (a + a' + c) + f a + f a' + f c = f (a + a') + f (a + c) + f (a' + c))
    (h1 : ∀ i, f (b i) = 0) (h2 : ∀ i j, i ≠ j → f (b i + b j) = 0) : ∀ a, f a = 0 := by sorry
