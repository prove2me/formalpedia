-- Prove2me | solution 1 for SimpleGraph.brooks_strong_ind
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:46:11.345359+00:00
-- url     : https://prove2.me/submissions/c1490693-a2f2-46a3-bf46-9da65f76cfbd

import Mathlib
import Definitions.hex_3d.hex_f3.Def_E617_Pairs
import Definitions.hex_32.hex_e2.Def_E617_Brooks
import Theorems.hex_b2.hex_fc.Thm_SimpleGraph_IsSubgraphDegenerate_isDegenerate
import Theorems.hex_de.hex_2c.Thm_SimpleGraph_IsDegeneracyOrdering_colorable
import Theorems.hex_6d.hex_67.Thm_SimpleGraph_isSubgraphDegenerate_of_connected_of_exists_degree_lt
import Theorems.hex_70.hex_ac.Thm_SimpleGraph_extend_cherry_coloring
import Theorems.hex_fc.hex_96.Thm_SimpleGraph_exists_isCutComp_of_not_connected
import Theorems.hex_89.hex_a1.Thm_SimpleGraph_exists_cherry_of_twoConnected

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma ind (b : Prop) [Decidable b] : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

end Erdos617
end

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

/-- Every `d`-degenerate graph is `(d + 1)`-colorable. -/
theorem IsDegenerate.colorable_of_finite {G : SimpleGraph V} {d : ℕ}
    (h : G.IsDegenerate d) : G.Colorable (d + 1) :=
  let ⟨_, hord⟩ := h; hord.colorable

/-- Every finite `d`-subgraph-degenerate graph is `(d + 1)`-colorable. -/
theorem IsSubgraphDegenerate.colorable_of_finite [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) : G.Colorable (d + 1) :=
  h.isDegenerate.colorable_of_finite

end Greedy

section Helpers

variable {V : Type*}

lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (v : S) :
    (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  refine Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ Finset.mem_coe.mpr
    ((mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

lemma cliqueFree_induce {G : SimpleGraph V} {m : ℕ} (h : G.CliqueFree m) (S : Set V) :
    (G.induce S).CliqueFree m := by
  intro s hs
  refine h (s.map ⟨Subtype.val, Subtype.val_injective⟩) ⟨?_, by simpa using hs.2⟩
  rintro _ ha _ hb hab
  obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
  exact hs.1 ha' hb' (fun hEq ↦ hab (congrArg Subtype.val hEq))

lemma card_subtype_lt_of_notMem [Fintype V] {S : Set V} [Fintype S] {w : V} (hw : w ∉ S) :
    Fintype.card S < Fintype.card V := by
  classical
  rw [← Set.toFinset_card, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩)

end Helpers

section NonRegular

variable {V : Type*}

/-- Every finite connected graph with maximum degree at most `k` and at least one vertex of degree
strictly less than `k` is `k`-colorable. -/
theorem colorable_of_connected_of_exists_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ k)
    (hlt : ∃ v, G.degree v < k) : G.Colorable k := by
  have ⟨_, hv₀⟩ := hlt
  have hk : k - 1 + 1 = k := by omega
  rw [← hk]
  exact (isSubgraphDegenerate_of_connected_of_exists_degree_lt hconn hdeg hlt).colorable_of_finite

end NonRegular

section Brooks

variable {V : Type*}

lemma exists_hasLaterNeighbor_list [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (r : V) :
    ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L) ∧ HasLaterNeighbor G r L := by
  have : Fintype V := Fintype.ofFinite V
  classical
  have hgrow : ∀ (n : ℕ) (L : List V), Fintype.card V - L.length = n →
      L.Nodup → r ∈ L → HasLaterNeighbor G r L →
      ∃ L' : List V, L'.Nodup ∧ (∀ v : V, v ∈ L') ∧ HasLaterNeighbor G r L' := by
    intro n
    induction n with
    | zero =>
      intro L hlen hnd _ hhl
      refine ⟨L, hnd, fun v ↦ ?_, hhl⟩
      have hcard : L.toFinset.card = Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnd]
        have hle : L.length ≤ Fintype.card V := by
          simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ L.toFinset
        omega
      exact List.mem_toFinset.mp ((Finset.eq_univ_of_card _ hcard) ▸ Finset.mem_univ v)
    | succ m ih =>
      intro L hlen hnd hrL hhl
      have hlt : L.toFinset.card < Fintype.card V := by
        rw [List.toFinset_card_of_nodup hnd]; omega
      obtain ⟨w, hw⟩ : ∃ w : V, w ∉ L := by
        by_contra hall; push Not at hall
        have huniv : L.toFinset = Finset.univ :=
          Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (hall v)
        rw [huniv, Finset.card_univ] at hlt; omega
      obtain ⟨p⟩ := hconn r w
      obtain ⟨a, haL, b, hbL, hab⟩ := exists_adj_mem_notMem_of_walk (S := {u | u ∈ L}) p hrL hw
      exact ih (b :: L) (by simp only [List.length_cons]; omega)
        (List.nodup_cons.mpr ⟨hbL, hnd⟩) (List.mem_cons_of_mem b hrL)
        ⟨Or.inr ⟨a, haL, hab.symm⟩, hhl⟩
  exact hgrow (Fintype.card V - 1) [r] rfl (List.nodup_singleton r) (List.mem_singleton_self r)
    ⟨Or.inl rfl, trivial⟩

lemma colorable_of_cherry [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hdeg : ∀ v, G.degree v ≤ k) {r x y : V}
    (hrx : G.Adj r x) (hry : G.Adj r y) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (hconn : (G.induce ({x, y}ᶜ : Set V)).Connected) : G.Colorable k := by
  classical
  have hr_mem : r ∈ ({x, y}ᶜ : Set V) := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hrx.ne, hry.ne⟩
  obtain ⟨Lsub, hLsub_nd, hLsub_all, hLsub_hl⟩ := exists_hasLaterNeighbor_list hconn ⟨r, hr_mem⟩
  let L : List V := Lsub.map Subtype.val
  have hL_hl : HasLaterNeighbor G r L := by
    clear hLsub_all
    induction Lsub with
    | nil => trivial
    | cons a tail ih =>
      rcases hLsub_hl with ⟨ha, htail⟩
      refine ⟨?_, ih (List.nodup_cons.mp hLsub_nd).2 htail⟩
      rcases ha with rfl | ⟨w, hw, hadj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w.1, List.mem_map_of_mem hw, hadj⟩
  let S₀ : Finset V := {x, y}
  let C₀ : (G.induce (S₀ : Set V)).Coloring (Fin k) :=
    Coloring.mk (fun _ ↦ ⟨0, hk⟩) <| by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : G.Adj a b := hab
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab'.ne rfl).elim
      · rw [Finset.mem_singleton.mp hb'] at hab'; exact (hxy_nadj hab').elim
      · rw [Finset.mem_singleton.mp ha'] at hab'; exact (hxy_nadj hab'.symm).elim
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hab'
        exact (hab'.ne rfl).elim
  refine extend_cherry_coloring hdeg hrx hry hxy_ne L S₀
    (hLsub_nd.map Subtype.val_injective) hL_hl (fun v ↦ ?_)
    (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    ⟨C₀, rfl⟩
  simp only [L, S₀, List.mem_map, Subtype.exists, Set.mem_compl_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun ⟨w, hw, _, hEq⟩ ↦ hEq ▸ hw, fun hv ↦ ⟨v, hv, hLsub_all ⟨v, by simpa using hv⟩, rfl⟩⟩

lemma colorable_glue_at_vertex {G : SimpleGraph V} {k : ℕ} {v : V} {S₁ S₂ : Set V}
    (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂) (hcov : ∀ w, w ∈ S₁ ∨ w ∈ S₂)
    (hsep : ∀ a ∈ S₁, ∀ b ∈ S₂, G.Adj a b → a = v ∨ b = v)
    (hcol₁ : (G.induce S₁).Colorable k) (hcol₂ : (G.induce S₂).Colorable k) :
    G.Colorable k := by
  classical
  obtain ⟨C₁⟩ := hcol₁; obtain ⟨C₂⟩ := hcol₂
  let σ : Fin k ≃ Fin k := Equiv.swap (C₂ ⟨v, hv₂⟩) (C₁ ⟨v, hv₁⟩)
  let C₂' : (G.induce S₂).Coloring (Fin k) :=
    Coloring.mk (fun w ↦ σ (C₂ w)) fun h ↦ σ.injective.ne (C₂.valid h)
  have hagree : C₂' ⟨v, hv₂⟩ = C₁ ⟨v, hv₁⟩ := Equiv.swap_apply_left _ _
  refine ⟨Coloring.mk (fun w ↦ if hw : w ∈ S₁ then C₁ ⟨w, hw⟩ else
    C₂' ⟨w, (hcov w).resolve_left hw⟩) ?_⟩
  intro a b hab
  by_cases ha : a ∈ S₁ <;> by_cases hb : b ∈ S₁
  · simp only [ha, hb, ↓reduceDIte]; exact C₁.valid hab
  · simp only [ha, hb, ↓reduceDIte]
    rcases hsep a ha b ((hcov b).resolve_left hb) hab with rfl | rfl
    · rw [← hagree]; exact C₂'.valid hab
    · exact (hb hv₁).elim
  · simp only [ha, hb, ↓reduceDIte]
    rcases hsep b hb a ((hcov a).resolve_left ha) hab.symm with rfl | rfl
    · rw [← hagree]; exact C₂'.valid hab
    · exact (ha hv₁).elim
  · simp only [ha, hb, ↓reduceDIte]; exact C₂'.valid hab

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph
end

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v, G.degree v ≤ k) → G.CliqueFree (k + 1) → G.Colorable k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ G _ hn hdeg hclique
    classical
    by_cases hconn : G.Connected
    · by_cases hlt : ∃ v, G.degree v < k
      · exact colorable_of_connected_of_exists_degree_lt hconn hdeg hlt
      · push Not at hlt
        have hreg : ∀ v, G.degree v = k := fun v ↦ le_antisymm (hdeg v) (hlt v)
        by_cases h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected
        · obtain ⟨r, x, y, hrx, hry, hxy_ne, hxy_nadj, hxy_conn⟩ :=
            exists_cherry_of_twoConnected hk hconn hreg hclique h2conn
          exact colorable_of_cherry (by omega) hdeg hrx hry hxy_ne hxy_nadj hxy_conn
        · push Not at h2conn
          obtain ⟨v, hv_nc⟩ := h2conn
          obtain ⟨w, hw_nbr⟩ : (G.neighborFinset v).Nonempty :=
            Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hreg v]; omega)
          obtain ⟨S, hwS, hS⟩ :=
            exists_isCutComp_of_not_connected ((mem_neighborFinset G v w).mp hw_nbr).ne' hv_nc
          let S₁ : Set V := insert v (S : Set V); let S₂ : Set V := (S : Set V)ᶜ
          have hcard₁ : Fintype.card S₁ < n := by
            obtain ⟨z, hzv, hzS⟩ := hS.exists_outside
            exact hn ▸ card_subtype_lt_of_notMem (w := z) (fun hz ↦ hz.elim hzv hzS)
          have hcard₂ : Fintype.card S₂ < n :=
            hn ▸ card_subtype_lt_of_notMem (w := w) (by simp [S₂, hwS])
          refine colorable_glue_at_vertex (Set.mem_insert v _) hS.notMem
            (fun u ↦ by by_cases hu : u ∈ S <;> simp [S₂, hu])
            (fun a ha b hb hab ↦ ha.elim Or.inl fun haS ↦
              (hS.boundary a haS b hab).elim Or.inr fun hbS ↦ (hb hbS).elim)
            (ih _ hcard₁ (G.induce S₁) rfl
              (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique S₁))
            (ih _ hcard₂ (G.induce S₂) rfl
              (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique S₂))
    · cases isEmpty_or_nonempty V with
      | inl _ => exact Colorable.of_isEmpty k
      | inr _ =>
        rw [colorable_iff_forall_connectedComponent]
        intro C
        change (G.induce C.supp).Colorable k
        have hlt_card : Fintype.card C.supp < n := by
          obtain ⟨w, hw⟩ : ∃ w : V, w ∉ C.supp := by
            by_contra hall; push Not at hall
            exact hconn (Connected.mk fun a b ↦
              ConnectedComponent.eq.mp ((hall a).trans (hall b).symm))
          exact hn ▸ card_subtype_lt_of_notMem hw
        exact ih _ hlt_card (G.induce C.supp) rfl
          (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (cliqueFree_induce hclique C.supp)
