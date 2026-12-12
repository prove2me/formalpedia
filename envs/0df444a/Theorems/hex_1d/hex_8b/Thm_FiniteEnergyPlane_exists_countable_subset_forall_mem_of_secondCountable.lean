-- Prove2me | Theorems.hex_1d.hex_8b.Thm_FiniteEnergyPlane_exists_countable_subset_forall_mem_of_secondCountable
-- name    : FiniteEnergyPlane.exists_countable_subset_forall_mem_of_secondCountable
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T17:08:42.922785+00:00
-- url     : https://prove2.me/theorems/1d8b4509-801a-5787-b9d7-50a76d980ef7
-- title:
--   Countable covers from a map into a second-countable space
-- statement:
--   Let $F:\alpha\to X$ be a map into a second-countable topological space $X$, let $B\subseteq\alpha$, and for each $s\in\alpha$ let $N(s)\subseteq\alpha$. Suppose that every $s\in B$ admits an open set $U\subseteq X$ with $F(s)\in U$ such that every $b\in B$ with $F(b)\in U$ lies in $N(s)$. Then there is a countable subset $S\subseteq B$ such that every $b\in B$ lies in $N(s)$ for some $s\in S$.
--
--   Role: a Lindelöf-type covering principle for families of neighbourhoods that are only known to contain the preimage of an open set under an arbitrary (not necessarily continuous or injective) map into a second-countable space. Used to extract countable subcovers of spaces of punctured disks.
--
--   **Formalization Note** `α` and `X` are arbitrary types; no topology on `α` is assumed. `N : α → Set α`, and the conclusion is `∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, b ∈ N s`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.15 and Section 11

import Mathlib

namespace FiniteEnergyPlane

open Topology TopologicalSpace

/-- Countable covers from a map into a second-countable space. Let `F : α → X` with `X`
second countable, `B ⊆ α`, and for each `s ∈ B` let `N s ⊆ α`. Suppose every `s ∈ B` has an open
`U ∋ F s` such that every `b ∈ B` with `F b ∈ U` lies in `N s`. Then some countable `S ⊆ B`
satisfies: every `b ∈ B` lies in `N s` for some `s ∈ S`. -/
theorem exists_countable_subset_forall_mem_of_secondCountable {α X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (F : α → X) (B : Set α) (N : α → Set α)
    (hN : ∀ s ∈ B, ∃ U : Set X, IsOpen U ∧ F s ∈ U ∧ ∀ b ∈ B, F b ∈ U → b ∈ N s) :
    ∃ S ⊆ B, S.Countable ∧ ∀ b ∈ B, ∃ s ∈ S, b ∈ N s := by
  sorry

end FiniteEnergyPlane
