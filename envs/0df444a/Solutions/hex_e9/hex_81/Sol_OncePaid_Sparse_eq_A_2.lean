-- Prove2me | solution 1 for OncePaid.Sparse.eq_A_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:12:53.594338+00:00
-- url     : https://prove2.me/submissions/1f6f9cad-a640-4561-aa3d-aa402a89fd88

import Mathlib
import Definitions.hex_85.hex_cd.Def_OncePaid_Sparse_BipHost

open OncePaid.Sparse

attribute [local instance] Classical.propDecidable

lemma oncepaid_edges_sum {L R : Type} [Fintype L] [Fintype R] (adj : L → R → Prop)
    (U : Finset L) (V : Finset R) :
    (edgesBetween adj U V : ℝ) =
      ∑ i : L, (if i ∈ U then (1 : ℝ) else 0) *
        biadjApply adj (fun j => if j ∈ V then (1 : ℝ) else 0) i := by
  have hc : edgesBetween adj U V =
      (Finset.univ.filter (fun p : L × R => adj p.1 p.2 ∧ p.1 ∈ U ∧ p.2 ∈ V)).card := by
    unfold edgesBetween
    convert Finset.card_bij (fun (e : Edge adj) _ => (e.left, e.right)) ?_ ?_ ?_ using 1
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨e.isAdj, he⟩
    · intro e _ f _ h
      simp only [Prod.mk.injEq] at h
      exact (Edge.ext_iff' e f).2 h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2, hp.1⟩, by simp [hp.2], rfl⟩
  rw [hc, Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold biadjApply
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : adj i j <;> by_cases h2 : i ∈ U <;> by_cases h3 : j ∈ V <;> simp [h1, h2, h3]

lemma oncepaid_row {L R : Type} [Fintype L] [Fintype R] (adj : L → R → Prop) (d : ℕ)
    (hreg : IsBiregular adj d) (i : L) :
    (∑ j : R, if adj i j then (1 : ℝ) else 0) = d := by
  have := hreg.1 i
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [Finset.sum_boole]
  exact_mod_cast this

lemma oncepaid_col {L R : Type} [Fintype L] [Fintype R] (adj : L → R → Prop) (d : ℕ)
    (hreg : IsBiregular adj d) (j : R) :
    (∑ i : L, if adj i j then (1 : ℝ) else 0) = d := by
  have := hreg.2 j
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [Finset.sum_boole]
  exact_mod_cast this

lemma oncepaid_ind_sum {α : Type} [Fintype α] (S : Finset α) :
    (∑ a : α, if a ∈ S then (1 : ℝ) else 0) = S.card := by
  rw [Finset.sum_boole]; simp

lemma oncepaid_ind_sq {α : Type} [Fintype α] (S : Finset α) (x : ℝ)
    (hS : (S.card : ℝ) = x * (Fintype.card α : ℝ)) :
    (∑ a : α, ((if a ∈ S then (1 : ℝ) else 0) - x) ^ 2) =
      (Fintype.card α : ℝ) * x * (1 - x) := by
  have h : ∀ a : α, ((if a ∈ S then (1 : ℝ) else 0) - x) ^ 2 =
      (if a ∈ S then (1 : ℝ) else 0) * (1 - 2 * x) + x ^ 2 := by
    intro a; split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, oncepaid_ind_sum, hS]
  simp; ring

lemma oncepaid_mixing {L R : Type} [Fintype L] [Fintype R] (adj : L → R → Prop)
    (hLR : Fintype.card R = Fintype.card L)
    (hreg : IsBiregular adj 102) (hspec : NontrivialSingularValuesLe adj 21)
    (U : Finset L) (V : Finset R) (x : ℝ)
    (hU : (U.card : ℝ) = x * (Fintype.card L : ℝ)) (hV : (V.card : ℝ) = x * (Fintype.card L : ℝ)) :
    (edgesBetween adj U V : ℝ) ≤
        102 * x ^ 2 * (Fintype.card L : ℝ) + 21 * x * (1 - x) * (Fintype.card L : ℝ) := by
  set n : ℝ := (Fintype.card L : ℝ)
  set u : L → ℝ := fun i => if i ∈ U then 1 else 0
  set v : R → ℝ := fun j => if j ∈ V then 1 else 0
  set g : R → ℝ := fun j => v j - x
  set h : L → ℝ := fun i => u i - x
  have hV' : (V.card : ℝ) = x * (Fintype.card R : ℝ) := by rw [hLR]; exact hV
  have hg0 : ∑ j, g j = 0 := by
    simp only [g, v, Finset.sum_sub_distrib]; rw [oncepaid_ind_sum, hV']; simp; ring
  have hg2 : ∑ j, g j ^ 2 = n * x * (1 - x) := by
    simp only [g, v]; rw [oncepaid_ind_sq V x hV', hLR]
  have hh2 : ∑ i, h i ^ 2 = n * x * (1 - x) := by
    simp only [h, u]; rw [oncepaid_ind_sq U x hU]
  have hAv : ∀ i, biadjApply adj v i = biadjApply adj g i + 102 * x := by
    intro i
    unfold biadjApply
    have := oncepaid_row adj 102 hreg i
    have e : ∀ j, (if adj i j then v j else 0) =
        (if adj i j then g j else 0) + x * (if adj i j then (1 : ℝ) else 0) := by
      intro j; split_ifs <;> simp [g]
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, this]; push_cast; ring
  have hAg : ∑ i, biadjApply adj g i = 0 := by
    unfold biadjApply
    rw [Finset.sum_comm]
    have : ∀ j, (∑ i : L, if adj i j then g j else 0) = 102 * g j := by
      intro j
      have := oncepaid_col adj 102 hreg j
      have e : ∀ i, (if adj i j then g j else 0) = g j * (if adj i j then (1 : ℝ) else 0) := by
        intro i; split_ifs <;> simp
      simp_rw [e]; rw [← Finset.mul_sum, this]; push_cast; ring
    simp_rw [this]; rw [← Finset.mul_sum, hg0]; ring
  have hsum : (edgesBetween adj U V : ℝ) =
      ∑ i, h i * biadjApply adj g i + 102 * x ^ 2 * n := by
    rw [oncepaid_edges_sum]
    have e : ∀ i, u i * biadjApply adj v i =
        h i * biadjApply adj g i + x * biadjApply adj g i + 102 * x * u i := by
      intro i; rw [hAv]; simp only [h]; ring
    rw [Finset.sum_congr rfl fun i _ => e i]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hAg]
    simp only [u]; rw [oncepaid_ind_sum, hU]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ h (biadjApply adj g)
  have hsp := hspec g hg0
  rw [hh2] at hcs
  rw [hg2] at hsp
  set S := ∑ i, h i * biadjApply adj g i
  set t := n * x * (1 - x)
  have ht : 0 ≤ t := by rw [← hh2]; positivity
  have hS2 : S ^ 2 ≤ (21 * t) ^ 2 := by
    calc S ^ 2 ≤ t * ∑ i, biadjApply adj g i ^ 2 := hcs
      _ ≤ t * (21 ^ 2 * t) := mul_le_mul_of_nonneg_left hsp ht
      _ = (21 * t) ^ 2 := by ring
  have : S ≤ 21 * t := by nlinarith [sq_nonneg (S + 21 * t)]
  rw [hsum]
  simp only [t] at this
  nlinarith

theorem solution {L R : Type} [Fintype L] [Fintype R] (adj : L → R → Prop)
    (hLR : Fintype.card R = Fintype.card L) (hn : 3 < Fintype.card L)
    (hreg : IsBiregular adj 102) (hspec : NontrivialSingularValuesLe adj 21)
    (U : Finset L) (V : Finset R) (x : ℝ)
    (hU : (U.card : ℝ) = x * (Fintype.card L : ℝ)) (hV : (V.card : ℝ) = x * (Fintype.card L : ℝ))
    (hx1 : 1 / 3 ≤ x) (hx2 : x ≤ 2 / 3) :
    (edgesBetween adj U V : ℝ) ≤
        102 * x ^ 2 * (Fintype.card L : ℝ) + 21 * x * (1 - x) * (Fintype.card L : ℝ) ∧
      (edgesBetween adj U V : ℝ) + (edgesOutside adj U V : ℝ) ≤
        (Fintype.card L : ℝ) * (102 - 162 * x * (1 - x)) ∧
      (Fintype.card L : ℝ) * (102 - 162 * x * (1 - x)) ≤ 66 * (Fintype.card L : ℝ) := by
  have h1 := oncepaid_mixing adj hLR hreg hspec U V x hU hV
  have hUc : ((Uᶜ).card : ℝ) = (1 - x) * (Fintype.card L : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ U), hU]; ring
  have hVc : ((Vᶜ).card : ℝ) = (1 - x) * (Fintype.card L : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ V), hV, hLR]; ring
  have h2 := oncepaid_mixing adj hLR hreg hspec Uᶜ Vᶜ (1 - x) hUc hVc
  have hout : edgesOutside adj U V = edgesBetween adj Uᶜ Vᶜ := by
    unfold edgesOutside edgesBetween
    congr 1
    ext e
    simp
  have hn0 : (0 : ℝ) ≤ Fintype.card L := by positivity
  refine ⟨h1, ?_, ?_⟩
  · rw [hout]; nlinarith
  · have : 0 ≤ (x - 1 / 3) * (2 / 3 - x) := mul_nonneg (by linarith) (by linarith)
    nlinarith
