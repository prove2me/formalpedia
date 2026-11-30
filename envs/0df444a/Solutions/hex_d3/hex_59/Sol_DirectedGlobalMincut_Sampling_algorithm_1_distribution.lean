-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.algorithm_1_distribution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:34.606748+00:00
-- url     : https://prove2.me/submissions/412be28e-5c7c-4c50-aeda-f0a426f0354a

import Mathlib
import Theorems.hex_91.hex_c1.Thm_DirectedGlobalMincut_Sampling_cut_polytope_swap_hull
import Theorems.hex_0d.hex_4e.Thm_DirectedGlobalMincut_Sampling_swap_structure_decomposition

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace ALG

variable {n m : ℕ}

lemma inc_eq (A : Finset (Fin m)) (e : Fin m) :
    incidence A e = ((if e ∈ A then 1 else 0 : ℕ) : ℝ) := by
  unfold incidence; split_ifs <;> simp

theorem main (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (T' : ι → Finset (Fin m)),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, 0 < p i → IsTree G r (T' i) ∧ ∀ e ∈ T' i, e ∈ T ∨ 0 < h e) ∧
      ∀ e, ∑ i, p i * incidence (T' i) e = (incidence T e + h e) / 2 := by
  obtain ⟨ι, inst, w, R, σ, hw0, hw1, hsw, hdec⟩ :=
    (cut_polytope_swap_hull G r T hT h).1 ⟨h0, htot, hcut⟩
  have hpair : ∀ i, ∃ T₁ T₂ : Finset (Fin m), 0 < w i → IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, (if e ∈ T₁ then 1 else 0) + (if e ∈ T₂ then 1 else 0) =
        ((if e ∈ T then 1 else 0) + (if e ∈ R i then 1 else 0) : ℕ) := by
    intro i
    by_cases hp : 0 < w i
    · obtain ⟨hsub, hnr, hun, hinj, hsurj, hmem⟩ := hsw i hp
      obtain ⟨_, T₁, T₂, h1, h2, h3⟩ :=
        swap_structure_decomposition G r T (R i) hT hsub hnr hun (σ i) hinj hmem hsurj
      exact ⟨T₁, T₂, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨T, T, fun h' => absurd h' hp⟩
  choose T₁ T₂ hT12 using hpair
  -- the real-valued pair identity
  have hreal : ∀ i, 0 < w i → ∀ e,
      incidence (T₁ i) e + incidence (T₂ i) e = incidence T e + incidence (R i) e := by
    intro i hp e
    have := (hT12 i hp).2.2 e
    rw [inc_eq, inc_eq, inc_eq, inc_eq, ← Nat.cast_add, ← Nat.cast_add, this]
  let T' : ι × Bool → Finset (Fin m) := fun x => if x.2 then T₁ x.1 else T₂ x.1
  let p : ι × Bool → ℝ := fun x => w x.1 / 2
  refine ⟨ι × Bool, inferInstance, p, T', fun x => by have := hw0 x.1; positivity, ?_, ?_, ?_⟩
  · simp only [p, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← hw1]
    apply Finset.sum_congr rfl
    intro i _; ring
  · rintro ⟨i, b⟩ hp
    have hpi : 0 < w i := by simp only [p] at hp; linarith
    obtain ⟨h1, h2, _⟩ := hT12 i hpi
    refine ⟨by cases b <;> simp [T', h1, h2], ?_⟩
    intro e he
    have hsum := hreal i hpi e
    have hin : incidence (T' (i, b)) e = 1 := by unfold incidence; rw [if_pos he]
    have hle : incidence (T' (i, b)) e ≤ incidence (T₁ i) e + incidence (T₂ i) e := by
      have a1 : 0 ≤ incidence (T₁ i) e := by unfold incidence; split_ifs <;> norm_num
      have a2 : 0 ≤ incidence (T₂ i) e := by unfold incidence; split_ifs <;> norm_num
      cases b
      · simp only [T', Bool.false_eq_true, if_false]; linarith
      · simp only [T', if_true]; linarith
    by_cases heT : e ∈ T
    · exact Or.inl heT
    · right
      have hR : e ∈ R i := by
        by_contra hR
        have : incidence T e + incidence (R i) e = 0 := by
          unfold incidence; rw [if_neg heT, if_neg hR]; norm_num
        linarith
      rw [hdec e]
      calc 0 < w i * incidence (R i) e := by unfold incidence; rw [if_pos hR]; linarith
        _ ≤ ∑ j, w j * incidence (R j) e :=
            Finset.single_le_sum (f := fun j => w j * incidence (R j) e)
              (fun j _ => mul_nonneg (hw0 j) (by unfold incidence; split_ifs <;> norm_num))
              (Finset.mem_univ i)
  · intro e
    simp only [p, T', Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true,
      if_false]
    have : ∀ i, w i / 2 * incidence (T₁ i) e + w i / 2 * incidence (T₂ i) e =
        w i / 2 * (incidence T e + incidence (R i) e) := by
      intro i
      rcases (hw0 i).lt_or_eq with hp | hz
      · rw [← mul_add, hreal i hp e]
      · rw [← hz]; ring
    simp_rw [this]
    rw [hdec e]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_div, hw1]
    have : ∑ i, w i / 2 * incidence (R i) e = (∑ i, w i * incidence (R i) e) / 2 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this]; ring

end ALG

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (T' : ι → Finset (Fin m)),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, 0 < p i → IsTree G r (T' i) ∧ ∀ e ∈ T' i, e ∈ T ∨ 0 < h e) ∧
      ∀ e, ∑ i, p i * incidence (T' i) e = (incidence T e + h e) / 2 :=
  ALG.main G r T hT h h0 htot hcut
