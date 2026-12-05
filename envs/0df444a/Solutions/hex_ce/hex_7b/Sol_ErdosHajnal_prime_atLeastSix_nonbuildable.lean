-- Prove2me | solution 1 for ErdosHajnal.prime_atLeastSix_nonbuildable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-05T00:32:07.591505+00:00
-- url     : https://prove2.me/submissions/22d61357-643b-4cb0-97ff-0f1e4ab37b42
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
import Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable
import Theorems.hex_3b.hex_b9.Thm_ErdosHajnal_atMostFive
import Theorems.hex_1c.hex_d3.Thm_ErdosHajnal_eh_of_leaf
import Theorems.hex_0c.hex_f9.Thm_ErdosHajnal_substitution
import Theorems.hex_7e.hex_42.Thm_ErdosHajnal_prime_six_leaffree
import Theorems.hex_9f.hex_1a.Thm_ErdosHajnal_prime_atLeastSeven_leaffree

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

/-- A graph which is not prime has a module of size between `2` and `|V| - 1`. -/
lemma exists_nontrivial_module {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : ¬ IsPrimeGraph G) :
    ∃ M : Finset V, IsModule G M ∧ 2 ≤ M.card ∧ M.card < Fintype.card V := by
  classical
  by_contra hcon
  apply h
  intro M hM
  by_contra hbad
  have hne : M ≠ ∅ := by
    intro h0
    exact hbad (Or.inl h0)
  have hnu : M ≠ Finset.univ := by
    intro hu
    exact hbad (Or.inr (Or.inl hu))
  have hc1 : M.card ≠ 1 := by
    intro h1
    exact hbad (Or.inr (Or.inr h1))
  have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hle : M.card ≤ Fintype.card V := Finset.card_le_univ M
  have hlt : M.card < Fintype.card V := by
    rcases lt_or_eq_of_le hle with h' | h'
    · exact h'
    · exact absurd (Finset.eq_univ_of_card M h') hnu
  exact hcon ⟨M, hM, by omega, hlt⟩

/-- The Erdős–Hajnal property is invariant under taking complements. -/
lemma eh_compl {W : Type} [Fintype W] {H : SimpleGraph W} :
    ErdosHajnalConjectureFor H → ErdosHajnalConjectureFor Hᶜ := by
  rintro ⟨c, hc, h⟩
  refine ⟨c, hc, ?_⟩
  intro V _ G hG
  have hG' : ¬ H ⊴ Gᶜ := by
    rw [← compl_isIndContained_compl]
    simpa using hG
  have hres := h Gᶜ hG'
  simpa [or_comm] using hres

/-- If every prime graph on fewer than `n` vertices has the Erdős–Hajnal
property, then so does every graph on fewer than `n` vertices: a non-prime graph
is a substitution instance of the quotient of the homogeneous partition attached
to a nontrivial module, and both the quotient and the blocks are smaller. -/
lemma eh_of_card_lt {n : ℕ}
    (hprime : ∀ {W : Type} [Fintype W], Fintype.card W < n → 6 ≤ Fintype.card W →
      ∀ (H : SimpleGraph W), IsPrimeGraph H → ErdosHajnalConjectureFor H) :
    ∀ (m : ℕ), m < n → ∀ {W : Type} [Fintype W], Fintype.card W = m →
      ∀ H : SimpleGraph W, ErdosHajnalConjectureFor H := by
  intro m
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm W _ hW H
    by_cases hpH : IsPrimeGraph H
    · by_cases h5 : Fintype.card W ≤ 5
      · exact atMostFive H h5
      · exact hprime (by omega) (by omega) H hpH
    · obtain ⟨M, hM, hM2, hMlt⟩ := exists_nontrivial_module hpH
      have hne : M.Nonempty := Finset.card_pos.mp (by omega)
      let Q : HomPartition H (Option {x : W // x ∉ M}) := modulePartition H M hM hne
      have hcompl : Fintype.card {x : W // x ∉ M} = Fintype.card W - M.card := by
        rw [Fintype.card_subtype_compl (fun x : W => x ∈ M), Fintype.card_coe M]
      have hquot : ErdosHajnalConjectureFor Q.quotient := by
        refine ih (Fintype.card (Option {x : W // x ∉ M})) ?_ ?_
          (W := Option {x : W // x ∉ M}) rfl Q.quotient
        · rw [Fintype.card_option, hcompl, hW]
          omega
        · rw [Fintype.card_option, hcompl, hW]
          omega
      have hparts : ∀ i : Option {x : W // x ∉ M},
          ErdosHajnalConjectureFor (H.induce (Q.block i : Set W)) := by
        intro i
        have hblock : (Q.block i).card < Fintype.card W := by
          match i with
          | none => exact hMlt
          | some x =>
              rw [show Q.block (some x) = {x.1} from rfl, Finset.card_singleton]
              omega
        refine ih (Q.block i).card ?_ ?_ (W := {x : W // x ∈ Q.block i})
          (Fintype.card_coe (Q.block i)) (H.induce (Q.block i : Set W))
        · omega
        · omega
      exact substitution H Q hquot hparts

end ErdosHajnal

open ErdosHajnal

/-- The Erdős–Hajnal property for prime graphs with at least six vertices that
are not buildable together with their complement.

The proof is a strong induction on the number of vertices.  If the graph has a
vertex of degree one, or its complement does, then the leaf reduction
`eh_of_leaf` applies to the smaller graph, which has the property by the
induction hypothesis (through the substitution reduction for non-prime graphs).
Otherwise both the graph and its complement are leaf-free, and the result is the
two remaining cases: the finite six-vertex case and the case of at least seven
vertices. -/
theorem solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : ErdosHajnal.IsPrimeGraph G) (h6 : 6 ≤ Fintype.card V)
    (_hb : ¬ (ErdosHajnal.IsBuildable G ∧ ErdosHajnal.IsBuildable Gᶜ)) :
    ErdosHajnalConjectureFor G := by
  classical
  have key : ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), ErdosHajnal.IsPrimeGraph G → 6 ≤ n →
        ErdosHajnalConjectureFor G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ hV G hG h6n
      have hprime : ∀ {W : Type} [Fintype W], Fintype.card W < n → 6 ≤ Fintype.card W →
          ∀ (H : SimpleGraph W), ErdosHajnal.IsPrimeGraph H →
            ErdosHajnalConjectureFor H := by
        intro W _ hW h6W H hH
        exact ih (Fintype.card W) hW W rfl H hH h6W
      have hall := ErdosHajnal.eh_of_card_lt hprime
      by_cases hn6 : n = 6
      · have hcard6 : Fintype.card V = 6 := by omega
        by_cases hl : ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w
        · obtain ⟨v, hv⟩ := hl
          have hcard' : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
            rw [Fintype.card_subtype_compl (fun x : V => x = v), Fintype.card_subtype_eq]
          have hcard : Fintype.card {x : V // x ≠ v} = 5 := by omega
          have hEH : ErdosHajnalConjectureFor
              (G.induce ({x : V | x ≠ v} : Set V)) :=
            hall 5 (by omega) hcard (G.induce _)
          exact ErdosHajnal.eh_of_leaf G v hv hEH
        · by_cases hlc : ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w
          · obtain ⟨v, hv⟩ := hlc
            have hcard' : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
              rw [Fintype.card_subtype_compl (fun x : V => x = v), Fintype.card_subtype_eq]
            have hcard : Fintype.card {x : V // x ≠ v} = 5 := by omega
            have hEHc : ErdosHajnalConjectureFor
                ((Gᶜ).induce ({x : V | x ≠ v} : Set V)) :=
              hall 5 (by omega) hcard ((Gᶜ).induce _)
            have hEH' : ErdosHajnalConjectureFor Gᶜ :=
              ErdosHajnal.eh_of_leaf Gᶜ v hv hEHc
            simpa using ErdosHajnal.eh_compl (H := Gᶜ) hEH'
          · exact ErdosHajnal.prime_six_leaffree G hG hcard6 hl hlc
      · have h7 : 7 ≤ n := by omega
        by_cases hl : ∃ v : V, ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w
        · obtain ⟨v, hv⟩ := hl
          have hcard' : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
            rw [Fintype.card_subtype_compl (fun x : V => x = v), Fintype.card_subtype_eq]
          have hcard : Fintype.card {x : V // x ≠ v} = n - 1 := by omega
          have hEH : ErdosHajnalConjectureFor
              (G.induce ({x : V | x ≠ v} : Set V)) :=
            hall (n - 1) (by omega) hcard (G.induce _)
          exact ErdosHajnal.eh_of_leaf G v hv hEH
        · by_cases hlc : ∃ v : V, ∃ w : V, Gᶜ.Adj v w ∧ ∀ u : V, Gᶜ.Adj v u → u = w
          · obtain ⟨v, hv⟩ := hlc
            have hcard' : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
              rw [Fintype.card_subtype_compl (fun x : V => x = v), Fintype.card_subtype_eq]
            have hcard : Fintype.card {x : V // x ≠ v} = n - 1 := by omega
            have hEHc : ErdosHajnalConjectureFor
                ((Gᶜ).induce ({x : V | x ≠ v} : Set V)) :=
              hall (n - 1) (by omega) hcard ((Gᶜ).induce _)
            have hEH' : ErdosHajnalConjectureFor Gᶜ :=
              ErdosHajnal.eh_of_leaf Gᶜ v hv hEHc
            simpa using ErdosHajnal.eh_compl (H := Gᶜ) hEH'
          · exact ErdosHajnal.prime_atLeastSeven_leaffree G hG (by omega) hl hlc
  exact key (Fintype.card V) V rfl G h h6
