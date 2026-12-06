-- Prove2me | solution 1 for MWMSLagrange.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:49:41.231076+00:00
-- url     : https://prove2.me/submissions/4f5cdaf6-5cc5-484e-ab6e-db13f2f32b84

import Mathlib
import Definitions.hex_4a.hex_cf.Def_MWMSLagrange_Instance
import Definitions.hex_53.hex_83.Def_MWMSLagrange_Instance_Nset
import Definitions.hex_f5.hex_3c.Def_MWMSLagrange_ubOnHand

open MWMSLagrange

/-- One base-stock step: order gap plus next inventory gap is at most inventory gap plus demand gap. -/
lemma mwms7_step (x x' y w w' : ℝ) :
    |max (y - x) 0 - max (y - x') 0| + |max (max y x - w) 0 - max (max y x' - w') 0|
      ≤ |x - x'| + |w - w'| := by
  have h1 : |max (max y x - w) 0 - max (max y x' - w') 0| ≤ |max y x - max y x'| + |w - w'| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := abs_sub (max y x - max y x') (w - w')
    calc |max y x - w - (max y x' - w')| = |(max y x - max y x') - (w - w')| := by ring_nf
      _ ≤ _ := this
  have h2 : |max (y - x) 0 - max (y - x') 0| + |max y x - max y x'| ≤ |x - x'| := by
    rcases le_total y x with h3 | h3 <;> rcases le_total y x' with h4 | h4
    · rw [max_eq_right (by linarith : y - x ≤ 0), max_eq_right (by linarith : y - x' ≤ 0),
        max_eq_right h3, max_eq_right h4]; simp
    · rw [max_eq_right (by linarith : y - x ≤ 0), max_eq_left (by linarith : 0 ≤ y - x'),
        max_eq_right h3, max_eq_left h4]
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ y - x), max_eq_right (by linarith : y - x' ≤ 0),
        max_eq_left h3, max_eq_right h4]
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ y - x), max_eq_left (by linarith : 0 ≤ y - x'),
        max_eq_left h3, max_eq_left h4]
      simp only [sub_self, abs_zero, add_zero]
      rw [show y - x - (y - x') = -(x - x') by ring, abs_neg]
  linarith

lemma mwms7_store {N T : ℕ} (y : Fin N → Fin T → ℝ) (ω ω' : Fin N × Fin T → ℝ) (i : Fin N) :
    |∑ t : Fin T, (max (y i t - ubOnHand y ω i t) 0 - max (y i t - ubOnHand y ω' i t) 0)|
      ≤ ∑ t : Fin T, |ω (i, t) - ω' (i, t)| := by
  set o : (Fin N × Fin T → ℝ) → ℕ → ℝ := fun ω n =>
    if h : n < T then max (y i ⟨n, h⟩ - ubOnHand y ω i n) 0 else 0 with ho
  set d : ℕ → ℝ := fun n => if h : n < T then |ω (i, ⟨n, h⟩) - ω' (i, ⟨n, h⟩)| else 0 with hd
  have key : ∀ n, |∑ k ∈ Finset.range n, (o ω k - o ω' k)|
      + |ubOnHand y ω i n - ubOnHand y ω' i n| ≤ ∑ k ∈ Finset.range n, d k := by
    intro n
    induction n with
    | zero => simp [ubOnHand]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      by_cases hn : n < T
      · have step := mwms7_step (ubOnHand y ω i n) (ubOnHand y ω' i n) (y i ⟨n, hn⟩)
          (ω (i, ⟨n, hn⟩)) (ω' (i, ⟨n, hn⟩))
        have e1 : ubOnHand y ω i (n + 1)
            = max (max (y i ⟨n, hn⟩) (ubOnHand y ω i n) - ω (i, ⟨n, hn⟩)) 0 := by
          simp [ubOnHand, hn]
        have e2 : ubOnHand y ω' i (n + 1)
            = max (max (y i ⟨n, hn⟩) (ubOnHand y ω' i n) - ω' (i, ⟨n, hn⟩)) 0 := by
          simp [ubOnHand, hn]
        have e3 : o ω n - o ω' n
            = max (y i ⟨n, hn⟩ - ubOnHand y ω i n) 0 - max (y i ⟨n, hn⟩ - ubOnHand y ω' i n) 0 := by
          simp [ho, hn]
        have e4 : d n = |ω (i, ⟨n, hn⟩) - ω' (i, ⟨n, hn⟩)| := by simp [hd, hn]
        rw [e1, e2, e3, e4]
        have := abs_add_le (∑ k ∈ Finset.range n, (o ω k - o ω' k))
          (max (y i ⟨n, hn⟩ - ubOnHand y ω i n) 0 - max (y i ⟨n, hn⟩ - ubOnHand y ω' i n) 0)
        linarith
      · have e1 : ubOnHand y ω i (n + 1) = 0 := by simp [ubOnHand, hn]
        have e2 : ubOnHand y ω' i (n + 1) = 0 := by simp [ubOnHand, hn]
        have e3 : o ω n - o ω' n = 0 := by simp [ho, hn]
        have e4 : d n = 0 := by simp [hd, hn]
        rw [e1, e2, e3, e4]
        simp only [add_zero, sub_self, abs_zero]
        linarith [abs_nonneg (ubOnHand y ω i n - ubOnHand y ω' i n)]
  have hL : ∑ t : Fin T, (max (y i t - ubOnHand y ω i t) 0 - max (y i t - ubOnHand y ω' i t) 0)
      = ∑ k ∈ Finset.range T, (o ω k - o ω' k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [ho, t.isLt]
  have hR : ∑ t : Fin T, |ω (i, t) - ω' (i, t)| = ∑ k ∈ Finset.range T, d k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [hd, t.isLt]
  rw [hL, hR]
  linarith [key T, abs_nonneg (ubOnHand y ω i T - ubOnHand y ω' i T)]

theorem solution {M N T : ℕ} (I : Instance M N) (Dbar : ℝ) (j : Fin M)
    (y : Fin N → Fin T → ℝ) (hy : ∀ i t, 0 ≤ y i t ∧ y i t ≤ Dbar)
    (ρ : Fin N → Fin M → ℝ) (hρ : ∀ i j, 0 ≤ ρ i j ∧ ρ i j ≤ 1)
    (ω ω' : Fin N × Fin T → ℝ) (hω : ∀ p, 0 ≤ ω p ∧ ω p ≤ Dbar)
    (hω' : ∀ p, 0 ≤ ω' p ∧ ω' p ≤ Dbar) (i₀ : Fin N) (t₀ : Fin T)
    (hdiff : ∀ p, p ≠ (i₀, t₀) → ω p = ω' p) :
    |(∑ t : Fin T, ∑ i ∈ I.Nset j, ρ i j * max (y i t - ubOnHand y ω i t) 0)
        - ∑ t : Fin T, ∑ i ∈ I.Nset j, ρ i j * max (y i t - ubOnHand y ω' i t) 0|
      ≤ 4 * ρ i₀ j * Dbar := by
  have hD : 0 ≤ Dbar := (hω (i₀, t₀)).1.trans (hω (i₀, t₀)).2
  have hρ0 : 0 ≤ ρ i₀ j := (hρ i₀ j).1
  have hgap : ∀ i, ∑ t : Fin T, |ω (i, t) - ω' (i, t)| ≤ if i = i₀ then Dbar else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
      have : ∑ t ∈ Finset.univ.erase t₀, |ω (i, t) - ω' (i, t)| = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [hdiff (i, t) (by simpa using Finset.ne_of_mem_erase ht), sub_self, abs_zero]
      rw [this, add_zero, abs_le]
      constructor <;> linarith [hω (i, t₀), hω' (i, t₀)]
    · exact le_of_eq (Finset.sum_eq_zero fun t _ => by
        rw [hdiff (i, t) (by simp [hi]), sub_self, abs_zero])
  calc _ = |∑ i ∈ I.Nset j, ρ i j * ∑ t : Fin T,
          (max (y i t - ubOnHand y ω i t) 0 - max (y i t - ubOnHand y ω' i t) 0)| := by
        congr 1
        simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
        rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin T)))]
    _ ≤ ∑ i ∈ I.Nset j, ρ i j * (if i = i₀ then Dbar else 0) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (hρ i j).1]
        exact mul_le_mul_of_nonneg_left ((mwms7_store y ω ω' i).trans (hgap i)) (hρ i j).1
    _ ≤ ρ i₀ j * Dbar := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> nlinarith [mul_nonneg hρ0 hD]
    _ ≤ 4 * ρ i₀ j * Dbar := by nlinarith [mul_nonneg hρ0 hD]
