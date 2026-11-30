-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.repetition_count_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:24:38.263203+00:00
-- url     : https://prove2.me/submissions/de88da3b-a0d6-43bc-acaa-a3c2671c1f7b

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace RCS

variable {n m : ℕ}

lemma tree_reach (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) (v : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r v := by
  obtain ⟨A, hV, hr, hA⟩ := hT
  have := A.reach v (by rw [hV]; exact Finset.mem_univ _)
  rw [hr, hA] at this; exact this

lemma tree_subset (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T) :
    T ⊆ G.arcs := by
  obtain ⟨A, _, _, hA⟩ := hT; rw [← hA]; exact A.arcs_subset

lemma tree_enters (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (S : Finset (Fin n)) (hS : IsRootedCut r S) : 1 ≤ (T ∩ G.enteringArcs S).card := by
  obtain ⟨⟨v, hv⟩, hr⟩ := hS
  have key : ∀ x, Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) r x →
      x ∈ S → ∃ a ∈ T, G.tail a ∉ S ∧ G.head a ∈ S := by
    intro x hx
    induction hx with
    | refl => intro h; exact absurd h hr
    | @tail y z _ hyz ih =>
      intro hz
      obtain ⟨a, ha, h1, h2⟩ := hyz
      by_cases hy : y ∈ S
      · exact ih hy
      · exact ⟨a, ha, h1 ▸ hy, h2 ▸ hz⟩
  obtain ⟨a, ha, h1, h2⟩ := key v (tree_reach G r T hT v) hv
  apply Finset.card_pos.2
  refine ⟨a, Finset.mem_inter.2 ⟨ha, ?_⟩⟩
  simp only [Digraph.enteringArcs, Finset.mem_filter]
  exact ⟨tree_subset G r T hT ha, h1, h2⟩

def G3 : Graph 3 4 := ⟨![0, 0, 1, 2], ![1, 2, 2, 1], Finset.univ⟩

lemma isTree_of (R : Finset (Fin 4)) (h1 : ∀ a ∈ R, G3.head a ≠ 0)
    (h2 : ∀ v : Fin 3, v ≠ 0 → ∃! a, a ∈ R ∧ G3.head a = v)
    (h3 : ∀ v : Fin 3, Relation.ReflTransGen (fun x y => ∃ a ∈ R, G3.tail a = x ∧ G3.head a = y) 0 v) :
    IsTree G3 0 R :=
  ⟨{ verts := Finset.univ, arcs := R, root := 0,
     arcs_subset := fun a _ => Finset.mem_univ a,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := h1,
     inDeg_one := fun v _ hv => h2 v hv,
     reach := fun v _ => h3 v }, rfl, rfl, rfl⟩

lemma step {R : Finset (Fin 4)} {x y : Fin 3} (a : Fin 4) (ha : a ∈ R) (hx : G3.tail a = x)
    (hy : G3.head a = y) {z : Fin 3}
    (h : Relation.ReflTransGen (fun x y => ∃ a ∈ R, G3.tail a = x ∧ G3.head a = y) z x) :
    Relation.ReflTransGen (fun x y => ∃ a ∈ R, G3.tail a = x ∧ G3.head a = y) z y :=
  h.tail ⟨a, ha, hx, hy⟩

lemma treeA : IsTree G3 0 {0, 1} := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨1, by decide, fun a ha => by revert a; decide⟩
  · intro v
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact step 0 (by decide) rfl rfl Relation.ReflTransGen.refl
    · exact step 1 (by decide) rfl rfl Relation.ReflTransGen.refl

lemma treeB : IsTree G3 0 {0, 2} := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨0, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨2, by decide, fun a ha => by revert a; decide⟩
  · intro v
    have h1 := step (R := {0, 2}) 0 (by decide) rfl rfl Relation.ReflTransGen.refl
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact h1
    · exact step 2 (by decide) rfl rfl h1

lemma treeC : IsTree G3 0 {1, 3} := by
  apply isTree_of
  · decide
  · intro v hv
    fin_cases v
    · exact absurd rfl hv
    · exact ⟨3, by decide, fun a ha => by revert a; decide⟩
    · exact ⟨1, by decide, fun a ha => by revert a; decide⟩
  · intro v
    have h1 := step (R := {1, 3}) 1 (by decide) rfl rfl Relation.ReflTransGen.refl
    fin_cases v
    · exact Relation.ReflTransGen.refl
    · exact step 3 (by decide) rfl rfl h1
    · exact h1

lemma ent : G3.enteringArcs ({1, 2} : Finset (Fin 3)) = {0, 1} := by decide

end RCS

open RCS in
theorem RCS.shp_main :
    ∃ (G : Graph 3 4) (x : Fin 4 → ℝ) (S : Finset (Fin 3)),
      x ∈ arborescencePolytope G 0 ∧ IsRootedCut 0 S ∧ ∑ e ∈ G.enteringArcs S, x e = 3 / 2 ∧
      ∀ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin 4)), (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        (∀ i, IsTree G 0 (U i)) → (∀ e, ∑ i, c i * incidence (U i) e = x e) →
        ∑ i, c i * (if OneRespects G (U i) S then 1 else 0) = 1 / 2 := by
  let x : Fin 4 → ℝ := ![3 / 4, 3 / 4, 1 / 4, 1 / 4]
  refine ⟨G3, x, {1, 2}, ?_, ⟨⟨1, by decide⟩, by decide⟩, ?_, ?_⟩
  · unfold arborescencePolytope
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 3, inferInstance, ![1 / 2, 1 / 4, 1 / 4],
      ![incidence {0, 1}, incidence {0, 2}, incidence {1, 3}], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · intro i; fin_cases i
      · exact ⟨_, treeA, rfl⟩
      · exact ⟨_, treeB, rfl⟩
      · exact ⟨_, treeC, rfl⟩
    · funext e
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases e <;> simp [incidence, x] <;> norm_num
  · rw [ent]; simp [x]; norm_num
  · intro k c U hc0 hc1 hU hm
    have hX : ∀ i, (if OneRespects G3 (U i) {1, 2} then (1 : ℝ) else 0) =
        2 - ∑ e ∈ G3.enteringArcs {1, 2}, incidence (U i) e := by
      intro i
      have h1 := tree_enters G3 0 (U i) (hU i) {1, 2} ⟨⟨1, by decide⟩, by decide⟩
      have h2 : (U i ∩ G3.enteringArcs {1, 2}).card ≤ 2 := by
        calc _ ≤ (G3.enteringArcs ({1, 2} : Finset (Fin 3))).card :=
              Finset.card_le_card Finset.inter_subset_right
          _ = 2 := by rw [ent]; decide
      have hsum : ∑ e ∈ G3.enteringArcs {1, 2}, incidence (U i) e =
          ((U i ∩ G3.enteringArcs {1, 2}).card : ℝ) := by
        unfold incidence
        rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
      rw [hsum]
      unfold OneRespects
      by_cases h : (U i ∩ G3.enteringArcs {1, 2}).card = 1
      · rw [if_pos h, h]; norm_num
      · rw [if_neg h]
        have : (U i ∩ G3.enteringArcs {1, 2}).card = 2 := by omega
        rw [this]; norm_num
    simp_rw [hX]
    have : ∑ i, c i * (2 - ∑ e ∈ G3.enteringArcs {1, 2}, incidence (U i) e) =
        2 * ∑ i, c i - ∑ e ∈ G3.enteringArcs {1, 2}, ∑ i, c i * incidence (U i) e := by
      have e1 : ∑ i, c i * (2 - ∑ e ∈ G3.enteringArcs {1, 2}, incidence (U i) e) =
          ∑ i, 2 * c i - ∑ i, ∑ e ∈ G3.enteringArcs {1, 2}, c i * incidence (U i) e := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.mul_sum]; ring
      rw [e1, Finset.sum_comm, ← Finset.mul_sum]
    rw [this, hc1]
    simp_rw [hm]
    rw [ent]; simp [x]; norm_num

open RCS in
theorem solution :
    ∃ (G : Graph 3 4) (x : Fin 4 → ℝ) (S : Finset (Fin 3)),
      x ∈ arborescencePolytope G 0 ∧ IsRootedCut 0 S ∧ ∑ e ∈ G.enteringArcs S, x e = 3 / 2 ∧
      ∀ (k : ℕ) (c : Fin k → ℝ) (U : Fin k → Finset (Fin 4)), (∀ i, 0 ≤ c i) → ∑ i, c i = 1 →
        (∀ i, IsTree G 0 (U i)) → (∀ e, ∑ i, c i * incidence (U i) e = x e) →
        ∀ R : ℕ, ∑ σ : Fin R → Fin k, (∏ i, c (σ i)) *
          (if ∀ i, ¬ OneRespects G (U (σ i)) S then 1 else 0) = (1 / 2) ^ R := by
  obtain ⟨G, x, S, hx, hS, hxS, hall⟩ := RCS.shp_main
  refine ⟨G, x, S, hx, hS, hxS, fun k c U hc0 hc1 hU hm R => ?_⟩
  have hP := hall k c U hc0 hc1 hU hm
  have hprod : ∀ σ : Fin R → Fin k, (∏ i, c (σ i)) *
      (if ∀ i, ¬ OneRespects G (U (σ i)) S then (1 : ℝ) else 0) =
      ∏ i, (c (σ i) * (if ¬ OneRespects G (U (σ i)) S then 1 else 0)) := by
    intro σ
    rw [Finset.prod_mul_distrib]
    congr 1
    by_cases h : ∀ i, ¬ OneRespects G (U (σ i)) S
    · rw [if_pos h]; symm
      exact Finset.prod_eq_one (fun i _ => if_pos (h i))
    · rw [if_neg h]; push Not at h
      obtain ⟨i, hi⟩ := h
      symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg (not_not.2 hi)])
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (j : Fin k) =>
    c j * (if ¬ OneRespects G (U j) S then (1 : ℝ) else 0))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have : ∑ j, c j * (if ¬ OneRespects G (U j) S then (1 : ℝ) else 0) =
      1 - ∑ j, c j * (if OneRespects G (U j) S then 1 else 0) := by
    rw [← hc1, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    split_ifs <;> simp_all
  rw [this, hP]; norm_num
