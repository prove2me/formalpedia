-- Prove2me | solution 1 for Dangalchev2026.star_prism_add_R0Rk
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T12:20:58.722438+00:00
-- url     : https://prove2.me/submissions/9aa8d095-8685-4e97-a1c3-d1b289ccc0e2

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Mathlib

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ} [NeZero n]

/-- The star prism `S_n \bar S_n`. -/
abbrev KS (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) := compPrism (star n)

lemma weight_zero : weight (0 : ℕ∞) = 1 := by norm_num [weight]
lemma weight_one : weight 1 = (1/2 : ℚ) := by norm_num [weight]
lemma weight_two : weight 2 = (1/4 : ℚ) := by norm_num [weight]
lemma weight_three : weight 3 = (1/8 : ℚ) := by norm_num [weight]

lemma edist_le_two {W : Type*} {H : SimpleGraph W} {x y z : W} (h1 : H.Adj x y) (h2 : H.Adj y z) :
    H.edist x z ≤ 2 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans (by simp)

lemma edist_le_three {W : Type*} {H : SimpleGraph W} {x y z w : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) : H.edist x w ≤ 3 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))).trans (by simp)

lemma two_le_edist {W : Type*} {H : SimpleGraph W} {x y : W} (hne : x ≠ y) (hadj : ¬ H.Adj x y) :
    2 ≤ H.edist x y := by
  by_contra h
  rw [not_le] at h
  lift H.edist x y to ℕ using h.ne_top with k hk
  have : k < 2 := by exact_mod_cast h
  interval_cases k
  · exact hne (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact hadj (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm)

lemma edist_le_of_le {V : Type*} {G H : SimpleGraph V} (h : H ≤ G) (u v : V) :
    G.edist u v ≤ H.edist u v := by
  by_cases hr : H.edist u v = ⊤
  · simp [hr]
  · obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top hr
    rw [← hp]
    simpa using edist_le (p.map (SimpleGraph.Hom.ofLE h))

lemma star_adj {i j : Fin n} : (star n).Adj i j ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  rw [Dangalchev2026.star, starGraph_adj]

lemma KS_adj_inl_inl {i j : Fin n} :
    (KS n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ (i = 0 ∨ j = 0) := by
  simp [KS, compPrism, prismAdj, star_adj]

lemma KS_adj_inl_inr {i j : Fin n} : (KS n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  simp [KS, compPrism, prismAdj]

lemma KS_adj_inr_inl {i j : Fin n} : (KS n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by
  simp [KS, compPrism, prismAdj]

lemma KS_adj_inr_inr {i j : Fin n} :
    (KS n).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 := by
  simp [KS, compPrism, Dangalchev2026.prismAdj, star_adj]
  tauto

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ} [NeZero n]

lemma KS_neighbors_center {w : Fin n ⊕ Fin n} :
    (KS n).Adj (Sum.inr 0) w ↔ w = Sum.inl 0 := by
  cases w with
  | inl k =>
    rw [KS_adj_inr_inl]
    simp only [Sum.inl.injEq]
    exact eq_comm
  | inr k =>
    rw [KS_adj_inr_inr]
    simp

lemma KS_edist_inl_inl (i j : Fin n) :
    (KS n).edist (Sum.inl i) (Sum.inl j) =
      if i = j then 0 else if i = 0 ∨ j = 0 then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]; simp
  · rw [if_neg hij]
    by_cases h0 : i = 0 ∨ j = 0
    · rw [if_pos h0]
      exact edist_eq_one_iff_adj.2 ((KS_adj_inl_inl).2 ⟨hij, h0⟩)
    · rw [if_neg h0]
      have hi : i ≠ 0 := fun h => h0 (Or.inl h)
      have hj : j ≠ 0 := fun h => h0 (Or.inr h)
      have hH : ¬ (KS n).Adj (Sum.inl i) (Sum.inl j) := by
        rw [KS_adj_inl_inl]
        rintro ⟨-, h⟩
        exact h0 h
      refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inl j)
        (by simp [Sum.inl.injEq, hij]) hH)
      exact edist_le_two (H := KS n) (y := Sum.inl 0)
        (by rw [KS_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
        (by rw [KS_adj_inl_inl]; exact ⟨fun h => hj h.symm, Or.inl rfl⟩)

lemma KS_edist_inl_inr (i j : Fin n) :
    (KS n).edist (Sum.inl i) (Sum.inr j) = if i = j then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    exact edist_eq_one_iff_adj.2 ((KS_adj_inl_inr).2 hij)
  · rw [if_neg hij]
    have hH : ¬ (KS n).Adj (Sum.inl i) (Sum.inr j) := by
      rw [KS_adj_inl_inr]; exact hij
    refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inr j)
      (by simp [Sum.inl.injEq, hij]) hH)
    by_cases hi : i = 0
    · subst hi
      exact edist_le_two (H := KS n) (y := Sum.inl j)
        (by rw [KS_adj_inl_inl]; exact ⟨hij, Or.inl rfl⟩)
        ((KS_adj_inl_inr).2 rfl)
    · by_cases hj : j = 0
      · subst hj
        exact edist_le_two (H := KS n) (y := Sum.inl 0)
          (by rw [KS_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
          ((KS_adj_inl_inr).2 rfl)
      · exact edist_le_two (H := KS n) (y := Sum.inr i)
          ((KS_adj_inl_inr).2 rfl)
          ((KS_adj_inr_inr).2 ⟨hij, hi, hj⟩)

lemma KS_edist_inr_inr (i j : Fin n) :
    (KS n).edist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else if i = 0 ∨ j = 0 then 3 else 1 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]; simp
  · rw [if_neg hij]
    by_cases h0 : i = 0 ∨ j = 0
    · rw [if_pos h0]
      have hH : ¬ (KS n).Adj (Sum.inr i) (Sum.inr j) := by
        rw [KS_adj_inr_inr]
        rintro ⟨-, hi, hj⟩
        exact h0.elim hi hj
      refine le_antisymm ?_ ?_
      · rcases h0 with hi0 | hj0
        · subst hi0
          have hj : j ≠ 0 := fun h => hij (by simp [h])
          exact edist_le_three (H := KS n)
            ((KS_adj_inr_inl).2 rfl)
            (by rw [KS_adj_inl_inl]; exact ⟨fun h => hj h.symm, Or.inl rfl⟩)
            ((KS_adj_inl_inr).2 rfl)
        · subst hj0
          have hi : i ≠ 0 := fun h => hij (by simp [h])
          exact edist_le_three (H := KS n)
            ((KS_adj_inr_inl).2 rfl)
            (by rw [KS_adj_inl_inl]; exact ⟨hi, Or.inr rfl⟩)
            ((KS_adj_inl_inr).2 rfl)
      · have hgt : 2 < (KS n).edist (Sum.inr i) (Sum.inr j) := by
          rw [two_lt_edist_iff]
          refine ⟨by simp [Sum.inr.injEq, hij], hH, ?_⟩
          rw [← Set.not_nonempty_iff_eq_empty]
          rintro ⟨w, hw⟩
          rw [mem_commonNeighbors] at hw
          obtain ⟨h1, h2⟩ := hw
          rcases h0 with hi0 | hj0
          · subst hi0
            have hj : j ≠ 0 := fun h => hij (by simp [h])
            rw [KS_neighbors_center] at h1
            subst w
            rw [KS_adj_inr_inl] at h2
            exact hj h2
          · subst hj0
            have hi : i ≠ 0 := fun h => hij (by simp [h])
            rw [KS_neighbors_center] at h2
            subst w
            rw [KS_adj_inr_inl] at h1
            exact hi h1
        rw [show (3:ℕ∞) = 2+1 by norm_num]
        exact Order.add_one_le_of_lt hgt
    · rw [if_neg h0]
      have hi : i ≠ 0 := fun h => h0 (Or.inl h)
      have hj : j ≠ 0 := fun h => h0 (Or.inr h)
      exact edist_eq_one_iff_adj.2 ((KS_adj_inr_inr).2 ⟨hij, hi, hj⟩)

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ} [NeZero n]

lemma edist_sup_fromEdgeSet_of_le_two {V : Type*} {G : SimpleGraph V} {x y u v : V}
    (hne : s(u, v) ≠ s(x, y)) (h2 : G.edist u v ≤ 2) :
    (G ⊔ fromEdgeSet {s(x, y)}).edist u v = G.edist u v := by
  have hle : (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≤ G.edist u v :=
    edist_le_of_le (by simp) u v
  have hAdj : (G ⊔ fromEdgeSet {s(x, y)}).Adj u v ↔ G.Adj u v := by
    rw [sup_adj, fromEdgeSet_adj]
    constructor
    · rintro (h | ⟨hmem, -⟩)
      · exact h
      · simp only [Set.mem_singleton_iff] at hmem
        exact absurd hmem hne
    · exact Or.inl
  rcases lt_or_eq_of_le h2 with hlt | heq
  · lift G.edist u v to ℕ using ne_top_of_lt hlt with k hk
    have hk2 : k < 2 := by exact_mod_cast hlt
    interval_cases k
    · have huv : u = v := SimpleGraph.edist_eq_zero_iff.1 hk.symm
      subst huv
      simp
    · have hadj : G.Adj u v := SimpleGraph.edist_eq_one_iff_adj.1 hk.symm
      have hh : (G ⊔ fromEdgeSet {s(x, y)}).edist u v = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.2 (hAdj.2 hadj)
      rw [hh]
      simpa using hk
  · rw [heq]
    have hHle : (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≤ 2 := by simpa [heq] using hle
    have hne0 : (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≠ 0 := by
      intro h
      have huv : u = v := SimpleGraph.edist_eq_zero_iff.1 h
      subst huv
      simp at heq
    have hne1 : (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≠ 1 := by
      intro h
      have hadj := SimpleGraph.edist_eq_one_iff_adj.1 h
      have hG : G.Adj u v := hAdj.1 hadj
      rw [SimpleGraph.edist_eq_one_iff_adj.2 hG] at heq
      norm_num at heq
    have hnotle1 : ¬ (G ⊔ fromEdgeSet {s(x, y)}).edist u v ≤ 1 := by
      intro h1
      rcases (SimpleGraph.edist_le_one_iff_adj_or_eq).1 h1 with hadj | huv
      · exact hne1 (SimpleGraph.edist_eq_one_iff_adj.2 hadj)
      · exact hne0 (by rw [huv]; simp)
    have hge2 : 2 ≤ (G ⊔ fromEdgeSet {s(x, y)}).edist u v := by
      have hlt : 1 < (G ⊔ fromEdgeSet {s(x, y)}).edist u v := not_le.1 hnotle1
      rw [show (2:ℕ∞) = 1+1 by norm_num]
      exact Order.add_one_le_of_lt hlt
    exact le_antisymm hHle hge2

lemma sum_delta_pair {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y) (c : ℚ) :
    ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0 : ℚ) = c := by
  have hrow : ∀ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0) =
      if u = x then c else 0 := by
    intro u
    by_cases hux : u = x
    · subst hux
      rw [if_pos rfl]
      simp only [true_and]
      have hmem : y ∈ Finset.univ.erase u :=
        Finset.mem_erase.2 ⟨fun h => hxy h.symm, Finset.mem_univ y⟩
      rw [Finset.sum_ite_eq', if_pos hmem]
    · rw [if_neg hux]
      exact Finset.sum_eq_zero fun v hv => by simp [hux]
  calc ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0 : ℚ)
      = ∑ u : α, (if u = x then c else 0) := Finset.sum_congr rfl fun u _ => hrow u
    _ = c := by rw [Finset.sum_ite_eq']; simp

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ} [NeZero n]

lemma add_adj {G : SimpleGraph (Fin n ⊕ Fin n)} {x y u v : Fin n ⊕ Fin n} (hxy : x ≠ y) :
    (G ⊔ fromEdgeSet {s(x, y)}).Adj u v ↔ G.Adj u v ∨ s(u, v) = s(x, y) := by
  rw [sup_adj, fromEdgeSet_adj]
  constructor
  · rintro (h | ⟨hmem, -⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hmem)
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨by simpa using h, ?_⟩
      intro huv
      subst huv
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hxy (h1.symm.trans h2)
      · exact hxy (h1.symm.trans h2).symm

/-- Weight surplus for the row of `R_0` after adding `R_0R_k`. -/
def dR (k : Fin n) : Fin n ⊕ Fin n → ℚ
  | Sum.inr j => if j = 0 then 0 else if j = k then 3/8 else 1/8
  | Sum.inl _ => 0

lemma dR_inl (k : Fin n) (j : Fin n) : dR k (Sum.inl j) = 0 := rfl
lemma dR_zero (k : Fin n) : dR k (Sum.inr 0) = 0 := by simp [dR]
lemma dR_eq (k : Fin n) (hk : k ≠ 0) : dR k (Sum.inr k) = 3/8 := by
  simp [dR, hk]
lemma dR_other {k j : Fin n} (hj : j ≠ 0) (hjk : j ≠ k) : dR k (Sum.inr j) = 1/8 := by
  simp [dR, hj, hjk]

lemma sum_dR {k : Fin n} (hk : k ≠ 0) :
    ∑ w : Fin n ⊕ Fin n, dR k w = ((n : ℚ) + 1) / 8 := by
  have hL : ∑ j : Fin n, dR k (Sum.inl j) = 0 := by simp [dR_inl]
  have hR : ∑ j : Fin n, dR k (Sum.inr j) =
      ∑ j : Fin n, ((1/8 : ℚ) + (if j = k then 1/4 else 0) - (if j = 0 then 1/8 else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj0 : j = 0
    · subst hj0; simp [dR, show (0 : Fin n) ≠ k from fun h => hk h.symm]
    · by_cases hjk : j = k
      · subst hjk; simp [dR, hk]; norm_num
      · simp [dR, hj0, hjk]
  rw [Fintype.sum_sum_type, hL, zero_add, hR, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq']
  simp
  ring

lemma sum_if_center_left (δ : Fin n ⊕ Fin n → ℚ) (h0 : δ (Sum.inr 0) = 0) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr 0 then δ v else 0) = ∑ w, δ w := by
  rw [Finset.sum_eq_single (Sum.inr 0)]
  · have hif : (∑ v ∈ Finset.univ.erase (Sum.inr 0), (if (Sum.inr 0 : Fin n ⊕ Fin n) = Sum.inr 0 then δ v else 0))
        = ∑ v ∈ Finset.univ.erase (Sum.inr 0), δ v := by
      apply Finset.sum_congr rfl; intro v _; simp
    rw [hif,
      ← Finset.sum_erase_add (Finset.univ) δ (Finset.mem_univ (Sum.inr 0)), h0, add_zero]
  · intro u hu hux
    exact Finset.sum_eq_zero fun v hv => by simp [hux]
  · intro hx; exact absurd (Finset.mem_univ (Sum.inr 0)) hx

lemma sum_if_center_right (δ : Fin n ⊕ Fin n → ℚ) (h0 : δ (Sum.inr 0) = 0) :
    ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
        (if v = Sum.inr 0 then δ u else 0) = ∑ w, δ w := by
  have hrow : ∀ u : Fin n ⊕ Fin n,
      ∑ v ∈ Finset.univ.erase u, (if v = Sum.inr 0 then δ u else 0) = δ u := by
    intro u
    by_cases hu : u = Sum.inr 0
    · subst hu
      rw [h0]
      exact Finset.sum_eq_zero fun v hv => by simp
    · rw [Finset.sum_ite_eq' (Finset.univ.erase u) (Sum.inr 0) (fun _ => δ u)]
      rw [if_pos (Finset.mem_erase.2 ⟨fun h => hu h.symm, Finset.mem_univ _⟩)]
  exact Finset.sum_congr rfl fun u _ => hrow u

set_option maxHeartbeats 2000000 in
lemma closeness_add_R0Rk {k : Fin n} (hk : k ≠ 0) :
    closeness ((KS n) ⊔ fromEdgeSet {s(Sum.inr 0, Sum.inr k)}) =
      closeness (KS n) + ((n : ℚ) + 1) / 4 := by
  let H := (KS n) ⊔ fromEdgeSet {s(Sum.inr 0, Sum.inr k)}
  have hxy : (Sum.inr 0 : Fin n ⊕ Fin n) ≠ Sum.inr k := by
    simp [show (0 : Fin n) ≠ k from fun h => hk h.symm]
  have hHk : H.edist (Sum.inr 0) (Sum.inr k) = 1 := by
    refine edist_eq_one_iff_adj.2 ?_
    exact (add_adj hxy).2 (Or.inr rfl)
  have hHj : ∀ j : Fin n, j ≠ 0 → j ≠ k → H.edist (Sum.inr 0) (Sum.inr j) = 2 := by
    intro j hj0 hjk
    have hHle : H.edist (Sum.inr 0) (Sum.inr j) ≤ 2 := by
      refine edist_le_two (H := H) (y := Sum.inr k) ?_ ?_
      · exact (add_adj hxy).2 (Or.inr rfl)
      · exact (add_adj hxy).2 (Or.inl ((KS_adj_inr_inr).2 ⟨fun h => hjk h.symm, hk, hj0⟩))
    have hne : (Sum.inr 0 : Fin n ⊕ Fin n) ≠ Sum.inr j := by
      simp [show (0 : Fin n) ≠ j from fun h => hj0 h.symm]
    have hHne : ¬ H.Adj (Sum.inr 0) (Sum.inr j) := by
      rw [add_adj hxy]
      rintro (h | h)
      · rw [KS_adj_inr_inr] at h; exact h.2.1 rfl
      · rw [Sym2.eq_iff] at h
        rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact hjk (Sum.inr.inj h2)
        · exact hxy h1
    exact le_antisymm hHle (two_le_edist hne hHne)
  have hdiff : ∀ u v : Fin n ⊕ Fin n,
      weight (H.edist u v) = weight ((KS n).edist u v) +
        (if u = Sum.inr 0 then dR k v else 0) + (if v = Sum.inr 0 then dR k u else 0) := by
    intro u v
    rcases u with i | i <;> rcases v with j | j
    · have h2 : (KS n).edist (Sum.inl i) (Sum.inl j) ≤ 2 := by
        rw [KS_edist_inl_inl]; split_ifs <;> norm_num
      have hne : s(Sum.inl i, Sum.inl j) ≠ s(Sum.inr 0, Sum.inr k) := by simp
      rw [show H.edist (Sum.inl i) (Sum.inl j) = (KS n).edist (Sum.inl i) (Sum.inl j) from
        edist_sup_fromEdgeSet_of_le_two hne h2]
      simp [dR_inl]
    · have h2 : (KS n).edist (Sum.inl i) (Sum.inr j) ≤ 2 := by
        rw [KS_edist_inl_inr]; split_ifs <;> norm_num
      have hne : s(Sum.inl i, Sum.inr j) ≠ s(Sum.inr 0, Sum.inr k) := by simp
      rw [show H.edist (Sum.inl i) (Sum.inr j) = (KS n).edist (Sum.inl i) (Sum.inr j) from
        edist_sup_fromEdgeSet_of_le_two hne h2]
      simp [dR_inl]
    · have h2 : (KS n).edist (Sum.inr i) (Sum.inl j) ≤ 2 := by
        rw [SimpleGraph.edist_comm]; rw [KS_edist_inl_inr]; split_ifs <;> norm_num
      have hne : s(Sum.inr i, Sum.inl j) ≠ s(Sum.inr 0, Sum.inr k) := by simp
      rw [show H.edist (Sum.inr i) (Sum.inl j) = (KS n).edist (Sum.inr i) (Sum.inl j) from
        edist_sup_fromEdgeSet_of_le_two hne h2]
      by_cases hi : i = 0
      · subst hi; simp [dR_inl]
      · simp [dR_inl, hi]
    · by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp [dR_zero]
        · by_cases hjk : j = k
          · subst j
            rw [hHk, KS_edist_inr_inr]
            simp [dR_eq k hk, hk, show (0 : Fin n) ≠ k from fun h => hk h.symm, weight_one, weight_two, weight_three]
            norm_num
          · rw [hHj j hj hjk, KS_edist_inr_inr]
            simp [dR_other hj hjk, hj, show (0 : Fin n) ≠ j from fun h => hj h.symm, weight_one, weight_two, weight_three]
            norm_num
      · by_cases hj : j = 0
        · subst hj
          by_cases hik : i = k
          · subst i
            rw [SimpleGraph.edist_comm (G := H) (u := Sum.inr k) (v := Sum.inr 0), hHk,
              KS_edist_inr_inr]
            simp [dR_eq k hk, hk, show (0 : Fin n) ≠ k from fun h => hk h.symm, weight_one, weight_two, weight_three]
            norm_num
          · rw [SimpleGraph.edist_comm (G := H) (u := Sum.inr i) (v := Sum.inr 0),
              hHj i hi hik, KS_edist_inr_inr]
            simp [dR_other hi hik, hi, show (0 : Fin n) ≠ i from fun h => hi h.symm, weight_one, weight_two, weight_three]
            norm_num
        · have h2 : (KS n).edist (Sum.inr i) (Sum.inr j) ≤ 2 := by
            rw [KS_edist_inr_inr]
            by_cases hij : i = j
            · rw [if_pos hij]; norm_num
            · rw [if_neg hij]
              by_cases h : i = 0 ∨ j = 0
              · exfalso; exact h.elim hi hj
              · rw [if_neg h]; norm_num
          have hne : s((Sum.inr i : Fin n ⊕ Fin n), Sum.inr j) ≠ s(Sum.inr 0, Sum.inr k) := by
            intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hi (Sum.inr.inj h1)
            · exact hj (Sum.inr.inj h2)
          rw [show H.edist (Sum.inr i) (Sum.inr j) = (KS n).edist (Sum.inr i) (Sum.inr j) from
            edist_sup_fromEdgeSet_of_le_two hne h2]
          simp [hi, hj]
  calc closeness H
      = ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((KS n).edist u v) +
           (if u = Sum.inr 0 then dR k v else 0) + (if v = Sum.inr 0 then dR k u else 0)) := by
        simp only [closeness]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hdiff u v
    _ = closeness (KS n) + (∑ w : (Fin n ⊕ Fin n), dR k w) + (∑ w : (Fin n ⊕ Fin n), dR k w) := by
        simp only [closeness, Finset.sum_add_distrib]
        rw [sum_if_center_left (dR k) (dR_zero k), sum_if_center_right (dR k) (dR_zero k)]
    _ = closeness (KS n) + ((n : ℚ) + 1) / 4 := by
        rw [sum_dR hk]
        ring

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) [NeZero n] (k : Fin n) (hk : k ≠ 0) :
    closeness (compPrism (star n) ⊔ fromEdgeSet {s(Sum.inr 0, Sum.inr k)}) =
      closeness (compPrism (star n)) + ((n : ℚ) + 1) / 4 := by
  simpa [Dangalchev2026.KS] using Dangalchev2026.closeness_add_R0Rk (k := k) hk
