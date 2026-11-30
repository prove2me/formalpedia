-- Prove2me | Theorems.hex_48.hex_51.Thm_GlobalTheory_T_isIntegral_or_isEmpty_subscheme_of_prime_charts
-- name    : GlobalTheory.T.isIntegral_or_isEmpty_subscheme_of_prime_charts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:27:39.087579+00:00
-- url     : https://prove2.me/theorems/4851c388-262c-5d52-a8b5-cf1e4fb25e77
-- title:
--   T: is Integral or is Empty subscheme of prime charts
-- statement:
--   The T construction uses the is Integral or is Empty subscheme of prime charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptySubschemeOfPrimeChartsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptySubschemeOfPrimeChartsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptySubschemeOfPrimeCharts
import Mathlib
import Definitions.hex_8f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptySubschemeOfPrimeChartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegral_or_isEmpty_subscheme_of_prime_charts : ∀ (Y : Scheme.{0}) (I : Y.IdealSheafData) (ι : Type) (W : ι → Y.affineOpens), (⨆ a, (W a).1 = ⊤) → (∀ a, I.ideal (W a) = ⊤ ∨ (I.ideal (W a)).IsPrime) → (∀ a b (ha : (I.ideal (W a)).IsPrime), I.ideal (W b) ≠ ⊤ → (W a).2.fromSpec ⟨I.ideal (W a), ha⟩ ∈ (W b).1) → IsIntegral I.subscheme ∨ IsEmpty I.subscheme := by sorry
