-- Prove2me | solution 1 for SimpleGraph.IsDegeneracyOrdering.colorable
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:41:29.158354+00:00
-- url     : https://prove2.me/submissions/5a1e63a7-7e85-4193-bdc8-ef4138ff154f

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

/-- Coercion of `SimpleGraph.earlierNeighborFinset` to a subset of `Fin n`. -/
theorem coe_earlierNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    (G.earlierNeighborFinset ord i : Set (Fin n)) =
      {j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} := by ext j; simp

/-- The cardinality of `G.earlierNeighborFinset ord i` equals the `Set.ncard` of the
corresponding set of earlier adjacent indices. -/
theorem card_earlierNeighborFinset_eq_ncard {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) :
    #(G.earlierNeighborFinset ord i) =
      ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard := by
  rw [← coe_earlierNeighborFinset, Set.ncard_coe_finset]

/-- Characterization of `SimpleGraph.IsDegeneracyOrdering` via `earlierNeighborFinset`. -/
theorem isDegeneracyOrdering_iff_card_earlierNeighborFinset_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {d n : ℕ} {ord : Fin n ≃ V} :
    G.IsDegeneracyOrdering d ord ↔ ∀ i : Fin n, #(G.earlierNeighborFinset ord i) ≤ d := by
  simp only [isDegeneracyOrdering_iff, card_earlierNeighborFinset_eq_ncard]

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

end Helpers

section NonRegular

variable {V : Type*}

end NonRegular

section Brooks

variable {V : Type*}

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph
end

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution {d n : ℕ} {G : SimpleGraph V} {ord : Fin n ≃ V}
    (h : G.IsDegeneracyOrdering d ord) : G.Colorable (d + 1) := by
  induction n generalizing V with
  | zero =>
    have : IsEmpty V := ord.symm.isEmpty
    exact Colorable.of_isEmpty (d + 1)
  | succ m ih =>
    classical
    let v_last : V := ord (Fin.last m)
    let S : Set V := {w : V | w ≠ v_last}
    let f : Fin m → S := fun k ↦
      ⟨ord k.castSucc, fun heq ↦ Fin.castSucc_ne_last k (ord.injective heq)⟩
    have hf_inj : Function.Injective f := fun _ _ heq ↦
      Fin.castSucc_injective m (ord.injective (congrArg Subtype.val heq))
    have hf_surj : Function.Surjective f := by
      rintro ⟨w, hw⟩
      have hne : ord.symm w ≠ Fin.last m := fun heq ↦ hw (by simp [v_last, ← heq])
      exact ⟨(ord.symm w).castPred hne, Subtype.ext (by simp [f])⟩
    let ord' : Fin m ≃ S := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hord'_val : ∀ k : Fin m, (ord' k).1 = ord k.castSucc := fun _ ↦ rfl
    have hord' : (G.induce S).IsDegeneracyOrdering d ord' := by
      intro k
      have hsub :
          Fin.castSucc '' ({j : Fin m | j < k ∧
            (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)) ⊆
          {j : Fin (m + 1) | j < k.castSucc ∧ G.Adj (ord j) (ord k.castSucc)} := by
        rintro _ ⟨_, ⟨hjlt, hadj⟩, rfl⟩
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hjlt, hadj⟩
      calc ({j : Fin m | j < k ∧ (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m)).ncard
          = (Fin.castSucc '' ({j : Fin m | j < k ∧
              (G.induce S).Adj (ord' j) (ord' k)} : Set (Fin m))).ncard :=
            (Set.ncard_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ ({j : Fin (m + 1) | j < k.castSucc ∧
              G.Adj (ord j) (ord k.castSucc)} : Set (Fin (m + 1))).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ d := h k.castSucc
    obtain ⟨C'⟩ := ih hord'
    let nbrs : Finset (Fin m) := Finset.univ.filter fun k ↦ G.Adj (ord k.castSucc) v_last
    have hnbrs_le : #nbrs ≤ d := by
      have hsub : nbrs.image Fin.castSucc ⊆ G.earlierNeighborFinset ord (Fin.last m) := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact mem_earlierNeighborFinset.mpr ⟨Fin.castSucc_lt_last k, (Finset.mem_filter.mp hk).2⟩
      calc #nbrs = #(nbrs.image Fin.castSucc) :=
            (Finset.card_image_of_injective _ (Fin.castSucc_injective m)).symm
        _ ≤ #(G.earlierNeighborFinset ord (Fin.last m)) := Finset.card_le_card hsub
        _ ≤ d := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp h (Fin.last m)
    let used : Finset (Fin (d + 1)) := nbrs.image fun k ↦ C' (ord' k)
    have hlt : #used < #(Finset.univ : Finset (Fin (d + 1))) := by
      calc #used ≤ #nbrs := Finset.card_image_le
        _ ≤ d := hnbrs_le
        _ < d + 1 := Nat.lt_succ_self d
        _ = #(Finset.univ : Finset (Fin (d + 1))) := by simp
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have havoid : ∀ {x : V} (hx : x ≠ v_last), G.Adj x v_last → C' ⟨x, hx⟩ ≠ c₀ := by
      intro x hx hadj hcol
      let k : Fin m := ord'.symm ⟨x, hx⟩
      have hxk : ord k.castSucc = x := by
        rw [← hord'_val k]; exact congrArg Subtype.val (ord'.apply_symm_apply ⟨x, hx⟩)
      have hk_mem : k ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk.symm ▸ hadj⟩
      exact hc₀ (Finset.mem_image.mpr ⟨k, hk_mem, by simpa [k] using hcol⟩)
    refine ⟨Coloring.mk (fun v ↦ if hv : v = v_last then c₀ else C' ⟨v, hv⟩) ?_⟩
    intro u w hadj
    by_cases hu : u = v_last <;> by_cases hw : w = v_last
    · subst hu; subst hw; exact (G.loopless.irrefl _ hadj).elim
    · simp only [hu, hw, ↓reduceDIte]; exact (havoid hw (hu ▸ hadj).symm).symm
    · simp only [hu, hw, ↓reduceDIte]; exact havoid hu (hw ▸ hadj)
    · simp only [hu, hw, ↓reduceDIte]; exact C'.valid hadj
