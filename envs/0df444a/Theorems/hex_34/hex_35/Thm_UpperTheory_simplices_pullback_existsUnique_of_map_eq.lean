-- Prove2me | Theorems.hex_34.hex_35.Thm_UpperTheory_simplices_pullback_existsUnique_of_map_eq
-- name    : UpperTheory.simplices_pullback_existsUnique_of_map_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:24.399171+00:00
-- url     : https://prove2.me/theorems/3435ca27-e9f1-56b5-b79e-6608763df3e0
-- title:
--   Upper Theory: simplices pullback exists Unique of map eq
-- statement:
--   The Upper Theory construction uses the simplices pullback exists Unique of map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SimplicesPullbackExistsUniqueOfMapEq.lean#L5-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/SimplicesPullbackExistsUniqueOfMapEq.lean#L5-L32

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_e2.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SimplicesPullbackExistsUniqueOfMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow

theorem UpperTheory.simplices_pullback_existsUnique_of_map_eq :
    ∀ {A B C : Spc} (r : A ⟶ C) (u : B ⟶ C) (k : ℕ) (T : Scheme.{0}) (x : Sx A k T) (y : Sx B k T), x.map r = y.map u →
        ∃! z : Sx (pullback r u) k T, z.map (pullback.fst r u) = x ∧ z.map (pullback.snd r u) = y := by sorry
