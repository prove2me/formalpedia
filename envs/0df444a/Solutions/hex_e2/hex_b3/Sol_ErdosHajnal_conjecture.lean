-- Prove2me | solution 1 for ErdosHajnal.conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-04T17:23:11.435486+00:00
-- url     : https://prove2.me/submissions/5a3d87f9-6717-41b9-8b04-2ece15ff3fba
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Theorems.hex_0c.hex_f9.Thm_ErdosHajnal_substitution
import Theorems.hex_41.hex_57.Thm_ErdosHajnal_prime

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

/-- The homogeneous partition attached to a nontrivial module `M`: the block of
`none` is `M`, and every vertex outside `M` is its own block. -/
noncomputable def modulePartition {V : Type} (G : SimpleGraph V) (M : Finset V)
    (hM : IsModule G M) (hne : M.Nonempty) :
    HomPartition G (Option {x : V // x ∉ M}) where
  block := fun i => match i with
    | none => M
    | some x => {x.1}
  nonempty := by
    intro i
    match i with
    | none => exact hne
    | some x => exact Finset.singleton_nonempty x.1
  pairwiseDisjoint := by
    intro i j hij
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some x => exact Finset.disjoint_singleton_right.mpr x.2
    | some x, none => exact Finset.disjoint_singleton_left.mpr x.2
    | some x, some y =>
        rw [Finset.disjoint_singleton]
        intro hxy
        exact hij (congrArg some (Subtype.ext hxy))
  cover := by
    intro v
    by_cases hv : v ∈ M
    · exact ⟨none, hv⟩
    · exact ⟨some ⟨v, hv⟩, by simp⟩
  homogeneous := by
    intro i j hij
    match i, j with
    | none, none => exact absurd rfl hij
    | none, some x =>
        rcases hM x.1 x.2 with h | h
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at hb
          subst hb
          exact (h a ha).symm
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at hb
          subst hb
          exact fun hc => h a ha hc.symm
    | some x, none =>
        rcases hM x.1 x.2 with h | h
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at ha
          subst ha
          exact h b hb
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at ha
          subst ha
          exact h b hb
    | some x, some y =>
        by_cases hxy : G.Adj x.1 y.1
        · left
          intro a ha b hb
          rw [Finset.mem_singleton] at ha hb
          subst ha
          subst hb
          exact hxy
        · right
          intro a ha b hb
          rw [Finset.mem_singleton] at ha hb
          subst ha
          subst hb
          exact hxy

end ErdosHajnal

open ErdosHajnal

/-- Every finite graph is a substitution instance of a prime graph: if `G` is not
prime, a nontrivial module `M` gives a homogeneous partition with blocks `M` and
the singletons outside `M`, whose quotient has fewer vertices. Strong induction
on the number of vertices, the substitution theorem and the prime case therefore
give the Erdős–Hajnal property for every finite graph. -/
theorem solution {W : Type} [Fintype W] (H : SimpleGraph W) :
    ErdosHajnalConjectureFor H := by
  classical
  have key : ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), ErdosHajnalConjectureFor G := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih V _ hV G
    by_cases hmod : ∃ M : Finset V, IsModule G M ∧ 2 ≤ M.card ∧ M.card < Fintype.card V
    · obtain ⟨M, hM, hM2, hMlt⟩ := hmod
      have hne : M.Nonempty := Finset.card_pos.mp (by omega)
      have hV2 : 2 ≤ Fintype.card V := le_trans hM2 (Finset.card_le_univ M)
      let Q : HomPartition G (Option {x : V // x ∉ M}) := modulePartition G M hM hne
      have hcompl : Fintype.card {x : V // x ∉ M} = Fintype.card V - M.card := by
        rw [Fintype.card_subtype_compl (fun x : V => x ∈ M), Fintype.card_coe M]
      have hquot : ErdosHajnalConjectureFor Q.quotient := by
        refine ih (Fintype.card (Option {x : V // x ∉ M})) ?_ (Option {x : V // x ∉ M})
          rfl Q.quotient
        rw [← hV, Fintype.card_option, hcompl]
        omega
      have hparts : ∀ i : Option {x : V // x ∉ M},
          ErdosHajnalConjectureFor (G.induce (Q.block i : Set V)) := by
        intro i
        have hblock : (Q.block i).card < Fintype.card V := by
          match i with
          | none => exact hMlt
          | some x =>
              rw [show Q.block (some x) = {x.1} from rfl, Finset.card_singleton]
              omega
        refine ih (Q.block i).card ?_ {x : V // x ∈ Q.block i}
          (Fintype.card_coe (Q.block i)) (G.induce (Q.block i : Set V))
        rw [← hV]
        exact hblock
      exact substitution G Q hquot hparts
    · have hprime : IsPrimeGraph G := by
        intro M hM
        by_contra hcon
        have hne : M ≠ ∅ := by
          intro h
          exact hcon (Or.inl h)
        have hnu : M ≠ Finset.univ := by
          intro h
          exact hcon (Or.inr (Or.inl h))
        have hc1 : M.card ≠ 1 := by
          intro h
          exact hcon (Or.inr (Or.inr h))
        have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        have hle : M.card ≤ Fintype.card V := Finset.card_le_univ M
        have hlt : M.card < Fintype.card V := by
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exact absurd (Finset.eq_univ_of_card M h) hnu
        exact hmod ⟨M, hM, by omega, hlt⟩
      exact prime G hprime
  exact key (Fintype.card W) W rfl H
