-- Prove2me | Theorems.hex_37.hex_d4.Thm_UpperTheory_mono_of_injective_on_simplices
-- name    : UpperTheory.mono_of_injective_on_simplices
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:45:25.572887+00:00
-- url     : https://prove2.me/theorems/37d436a6-77b4-5841-98b0-ba1749790037
-- title:
--   Upper Theory: mono of injective on simplices
-- statement:
--   The Upper Theory construction uses the mono of injective on simplices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MonoOfInjectiveOnSimplices.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MonoOfInjectiveOnSimplices.lean#L5-L15

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoOfInjectiveOnSimplices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow

theorem UpperTheory.mono_of_injective_on_simplices :
    ∀ {S S' : Spc} (f : S ⟶ S'), (∀ (k : ℕ) (T : Scheme.{0}), Function.Injective (fun x : Sx S k T => x.map f)) → Mono f := by sorry
