-- Prove2me | Theorems.hex_31.hex_b4.Thm_MetabelianHyperfinite_hyperfinite_of_eventual_finiteRelations
-- name    : MetabelianHyperfinite.hyperfinite_of_eventual_finiteRelations
-- status  : Proved
-- author  : @username
-- created : 2026-12-11T06:48:48.986922+00:00
-- url     : https://prove2.me/theorems/31b4f55f-6cac-54a7-b7ec-0534c42b93b8
-- title:
--   Hyperfinite exhaustion by tail intersections
-- statement:
--   Suppose each $F_n$ is a Borel equivalence relation with finite classes, $F_n\subseteq E$, and every $E$-pair belongs to all sufficiently late $F_n$. Then $E$ is hyperfinite.
-- source:
--   Hyperfiniteness of Borel actions of countable metabelian groups, supplied manuscript, December 11, 2026, SHA-256 57874532bb3baebb633302b9c9bb2a66fa75e867bc9d7c5650082c03001b2188, Section 7, the tail-intersection argument

import Definitions.hex_d4.hex_f8.Def_HellmanLevy_CBER_IsHyperfinite

set_option autoImplicit false

namespace MetabelianHyperfinite

theorem hyperfinite_of_eventual_finiteRelations {X : Type*} [MeasurableSpace X]
    (E : X → X → Prop) (F : ℕ → X → X → Prop)
    (hEq : ∀ n, Equivalence (F n))
    (hBorel : ∀ n, HellmanLevy.CBER.IsBorelRel (F n))
    (hFinite : ∀ n x, {y | F n x y}.Finite)
    (hSub : ∀ n x y, F n x y → E x y)
    (hEventually : ∀ x y, E x y → ∃ N, ∀ n, N ≤ n → F n x y) :
    HellmanLevy.CBER.IsHyperfinite E := by sorry

end MetabelianHyperfinite
