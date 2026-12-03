-- Prove2me | solution 1 for RevisitXor.claim_7_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:28:29.449972+00:00
-- url     : https://prove2.me/submissions/9d429662-a348-4817-949b-c070ed8a9ab3

import Mathlib
import Definitions.hex_ed.hex_67.Def_RevisitXor_wEdge

open RevisitXor

lemma rx73_sgn0 : sgn 0 = 1 := by simp [sgn]

lemma rx73_sgn1 : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

lemma rx73_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma rx73_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases rx73_cases a with rfl | rfl <;> rcases rx73_cases b with rfl | rfl <;>
    simp [rx73_sgn0, rx73_sgn1, show (1 : ZMod 2) + 1 = 0 from rfl]

lemma rx73_sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases rx73_cases a with rfl | rfl <;> simp [rx73_sgn0, rx73_sgn1]

lemma rx73_sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rx73_sgn_add, ih]

lemma rx73_orth {m : ℕ} (v : Cube m) :
    ∑ z : Cube m, sgn (v ⬝ᵥ z) = if v = 0 then (Fintype.card (Cube m) : ℝ) else 0 := by
  have h1 : ∀ z : Cube m, sgn (v ⬝ᵥ z) = ∏ i, sgn (v i * z i) := fun z => by
    simp only [dotProduct]; exact rx73_sgn_sum _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i c => sgn (v i * c))]
  split_ifs with hv
  · subst hv
    simp [rx73_sgn0, Fintype.card_fin]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have : v i = 1 := by
      rcases rx73_cases (v i) with h | h
      · exact absurd h hi
      · exact h
    rw [this]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
    simp [rx73_sgn0, rx73_sgn1]

lemma rx73_parseval {m : ℕ} (h : Cube m × Cube m → ZMod 2) (y : Cube m) :
    ∑ z : Cube m, wDir h y z ^ 2 = 1 := by
  set N : ℝ := (Fintype.card (Cube m) : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have key : ∀ z : Cube m, wDir h y z ^ 2 = N⁻¹ ^ 2 * ∑ x : Cube m, ∑ x' : Cube m,
      sgn (h (x, y)) * sgn (h (x', y)) * sgn ((x + x') ⬝ᵥ z) := by
    intro z
    simp only [wDir, ← hN]
    rw [mul_pow, sq (∑ x : Cube m, _), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    simp only [add_dotProduct, rx73_sgn_add]
    ring
  simp_rw [key]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have inner : ∀ x : Cube m, ∑ z : Cube m, ∑ x' : Cube m,
      sgn (h (x, y)) * sgn (h (x', y)) * sgn ((x + x') ⬝ᵥ z) = N := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, rx73_orth]
    rw [Finset.sum_eq_single x]
    · have : x + x = 0 := by ext i; exact CharTwo.add_self_eq_zero (x i)
      simp [this, rx73_sgn_sq, hN]
    · intro x' _ hx'
      have : x + x' ≠ 0 := by
        intro hc; apply hx'; ext i
        have := congrFun hc i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        exact (CharTwo.add_eq_zero.mp this).symm
      simp [this]
    · simp
  simp_rw [inner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
  field_simp

theorem solution {m : ℕ} (h : Cube m × Cube m → ZMod 2) (R : Finset (Cube m)) :
    ∑ y ∈ R, ∑ z ∈ R, wEdge h s(y, z) ^ 2 ≤ 4 * (R.card : ℝ) := by
  have step1 : ∀ y z : Cube m, wEdge h s(y, z) ^ 2 ≤
      2 * wDir h y z ^ 2 + 2 * wDir h z y ^ 2 := by
    intro y z
    by_cases hyz : y = z
    · simp only [wEdge, Sym2.lift_mk, hyz, if_true]; nlinarith [sq_nonneg (wDir h z z)]
    · simp only [wEdge, Sym2.lift_mk, hyz, if_false]
      nlinarith [sq_nonneg (wDir h y z - wDir h z y)]
  calc ∑ y ∈ R, ∑ z ∈ R, wEdge h s(y, z) ^ 2
      ≤ ∑ y ∈ R, ∑ z ∈ R, (2 * wDir h y z ^ 2 + 2 * wDir h z y ^ 2) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => step1 y z
    _ = 4 * ∑ y ∈ R, ∑ z ∈ R, wDir h y z ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun y z => wDir h z y ^ 2)]
        ring
    _ ≤ 4 * ∑ y ∈ R, ∑ z : Cube m, wDir h y z ^ 2 := by
        gcongr with y _
        exact Finset.subset_univ R
    _ = 4 * (R.card : ℝ) := by simp [rx73_parseval]
