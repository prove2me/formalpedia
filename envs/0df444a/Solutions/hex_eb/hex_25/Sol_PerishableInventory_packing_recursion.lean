-- Prove2me | solution 1 for PerishableInventory.packing_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-11-25T01:41:39.947937+00:00
-- url     : https://prove2.me/submissions/8a7858d9-bb73-4190-a4bf-366d59e6bc6a

import Mathlib
import Definitions.hex_90.hex_e1.Def_perishable_inventory_dynamics

open PerishableInventory

namespace PackingRecursionAux

lemma wc_subset_range {m n : ℕ} (hm : 1 ≤ m) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) : J ⊆ Finset.range n := by
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  intro i hi
  have := hJ'.1 i hi
  rw [Finset.mem_range]
  omega

lemma packing_set_finite (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Finite := by
  apply Set.Finite.subset (((Finset.range n).powerset.finite_toSet).image
    (fun J => ∑ i ∈ J, windowSurplus m d y i))
  rintro x ⟨J, hJ, rfl⟩
  exact ⟨J, Finset.mem_coe.2 (Finset.mem_powerset.2 (wc_subset_range hm hJ)), rfl⟩

lemma empty_mem (m n : ℕ) : (∅ : Finset ℕ) ∈ windowCollections m n := by
  show (∀ i ∈ (∅ : Finset ℕ), i + m ≤ n) ∧
    ∀ i ∈ (∅ : Finset ℕ), ∀ j ∈ (∅ : Finset ℕ), i < j → i + m ≤ j
  simp

lemma packing_set_nonempty (m n : ℕ) (d y : ℕ → ℝ) :
    {x : ℝ | ∃ J ∈ windowCollections m n, x = ∑ i ∈ J, windowSurplus m d y i}.Nonempty :=
  ⟨0, ∅, empty_mem m n, by simp⟩

lemma le_packing {m n : ℕ} (hm : 1 ≤ m) (d y : ℕ → ℝ) {J : Finset ℕ}
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J, windowSurplus m d y i ≤ packing m n d y :=
  le_csSup (packing_set_finite m n hm d y).bddAbove ⟨J, hJ, rfl⟩

lemma packing_attained (m n : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) :
    ∃ J ∈ windowCollections m n, packing m n d y = ∑ i ∈ J, windowSurplus m d y i :=
  (packing_set_nonempty m n d y).csSup_mem (packing_set_finite m n hm d y)

lemma packing_small {m n : ℕ} (hm : 1 ≤ m) (d y : ℕ → ℝ) (hn : n < m) :
    packing m n d y = 0 := by
  obtain ⟨J, hJ, hEq⟩ := packing_attained m n hm d y
  have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
  rw [hEq]
  exact Finset.sum_eq_zero (fun i hi => absurd (hJ'.1 i hi) (by omega))

lemma packing_rec {m n : ℕ} (hm : 1 ≤ m) (d y : ℕ → ℝ) (hn : m ≤ n) :
    packing m n d y =
      max (packing m (n - 1) d y) (packing m (n - m) d y + windowSurplus m d y (n - m)) := by
  apply le_antisymm
  · obtain ⟨J, hJ, hEq⟩ := packing_attained m n hm d y
    have hJ' : (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
    rw [hEq]
    by_cases hmem : n - m ∈ J
    · have hEr : J.erase (n - m) ∈ windowCollections m (n - m) := by
        show (∀ i ∈ J.erase (n - m), i + m ≤ n - m) ∧
          ∀ i ∈ J.erase (n - m), ∀ j ∈ J.erase (n - m), i < j → i + m ≤ j
        refine ⟨fun i hi => ?_, fun i hi j hj hij =>
          hJ'.2 i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij⟩
        have hi1 := Finset.ne_of_mem_erase hi
        have hi2 := Finset.mem_of_mem_erase hi
        have h3 := hJ'.1 i hi2
        rcases lt_or_gt_of_ne hi1 with hlt | hgt
        · exact hJ'.2 i hi2 (n - m) hmem hlt
        · have := hJ'.2 (n - m) hmem i hi2 hgt
          omega
      have hsplit := Finset.add_sum_erase J (windowSurplus m d y) hmem
      have hle := le_packing hm d y hEr
      have : ∑ i ∈ J, windowSurplus m d y i ≤
          packing m (n - m) d y + windowSurplus m d y (n - m) := by
        linarith
      exact le_max_of_le_right this
    · have hJ1 : J ∈ windowCollections m (n - 1) := by
        show (∀ i ∈ J, i + m ≤ n - 1) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j
        refine ⟨fun i hi => ?_, hJ'.2⟩
        have h3 := hJ'.1 i hi
        have hne : i ≠ n - m := fun h => by subst h; exact hmem hi
        omega
      exact le_max_of_le_left (le_packing hm d y hJ1)
  · apply max_le
    · obtain ⟨J, hJ, hEq⟩ := packing_attained m (n - 1) hm d y
      have hJ' : (∀ i ∈ J, i + m ≤ n - 1) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
      have hJn : J ∈ windowCollections m n := by
        show (∀ i ∈ J, i + m ≤ n) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j
        exact ⟨fun i hi => by have := hJ'.1 i hi; omega, hJ'.2⟩
      rw [hEq]
      exact le_packing hm d y hJn
    · obtain ⟨J, hJ, hEq⟩ := packing_attained m (n - m) hm d y
      have hJ' : (∀ i ∈ J, i + m ≤ n - m) ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → i + m ≤ j := hJ
      have hnot : n - m ∉ J := fun h => by have := hJ'.1 _ h; omega
      have hIns : insert (n - m) J ∈ windowCollections m n := by
        show (∀ i ∈ insert (n - m) J, i + m ≤ n) ∧
          ∀ i ∈ insert (n - m) J, ∀ j ∈ insert (n - m) J, i < j → i + m ≤ j
        refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
        · rcases Finset.mem_insert.1 hi with h | h
          · omega
          · have := hJ'.1 i h; omega
        · rcases Finset.mem_insert.1 hi with h1 | h1 <;>
            rcases Finset.mem_insert.1 hj with h2 | h2
          · omega
          · have := hJ'.1 j h2; omega
          · have := hJ'.1 i h1; omega
          · exact hJ'.2 i h1 j h2 hij
      have hins := Finset.sum_insert (f := windowSurplus m d y) hnot
      have hle := le_packing hm d y hIns
      rw [hEq]
      linarith

lemma packing_mono (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) :
    Monotone (fun y : ℕ → ℝ => packing m n d y) := by
  intro y y' hyy'
  obtain ⟨J, hJ, hEq⟩ := packing_attained m n hm d y
  show packing m n d y ≤ packing m n d y'
  rw [hEq]
  refine le_trans ?_ (le_packing hm d y' hJ)
  apply Finset.sum_le_sum
  intro i _
  have := hyy' i
  simp only [windowSurplus]
  linarith

lemma packing_convex (m n : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) :
    ConvexOn ℝ Set.univ (fun y : ℕ → ℝ => packing m n d y) := by
  refine ⟨convex_univ, ?_⟩
  intro y _ y' _ a b ha hb hab
  obtain ⟨J, hJ, hEq⟩ := packing_attained m n hm d (a • y + b • y')
  show packing m n d (a • y + b • y') ≤ a * packing m n d y + b * packing m n d y'
  rw [hEq]
  have h1 := le_packing hm d y hJ
  have h2 := le_packing hm d y' hJ
  have key : ∑ i ∈ J, windowSurplus m d (a • y + b • y') i =
      a * ∑ i ∈ J, windowSurplus m d y i + b * ∑ i ∈ J, windowSurplus m d y' i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [windowSurplus, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (∑ j ∈ Finset.range m, d (i + j)) * hab
  rw [key]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

end PackingRecursionAux

theorem solution (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) :
    (∀ (y : ℕ → ℝ) (n : ℕ), n < m → packing m n d y = 0) ∧
      (∀ (y : ℕ → ℝ) (n : ℕ), m ≤ n →
        packing m n d y =
          max (packing m (n - 1) d y) (packing m (n - m) d y + windowSurplus m d y (n - m))) ∧
      ∀ n : ℕ, ConvexOn ℝ Set.univ (fun y : ℕ → ℝ => packing m n d y) ∧
        Monotone (fun y : ℕ → ℝ => packing m n d y) :=
  ⟨fun y n hn => PackingRecursionAux.packing_small hm d y hn,
   fun y n hn => PackingRecursionAux.packing_rec hm d y hn,
   fun n => ⟨PackingRecursionAux.packing_convex m n hm d, PackingRecursionAux.packing_mono m n hm d⟩⟩
