-- Prove2me | solution 1 for LeeYangTensors.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:09:41.562485+00:00
-- url     : https://prove2.me/submissions/41a738ab-1831-4603-839e-515635ccd9a2

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

open LeeYangTensors

namespace LY5

/-- Splitting bit strings of length `n + n` into their two halves. -/
def appEquiv (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin (n + n) → Fin 2) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd n i))
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Fin.append_left a b i
    · exact Fin.append_right a b i
  right_inv v := by
    funext c
    refine Fin.addCases (fun i => ?_) (fun i => ?_) c
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i

/-- The generating polynomial of an operator tensor, written as a double sum over row and
column bit strings. -/
lemma genPoly_opTensor {n : ℕ} (P : QubitMatrix n) (w : Fin (n + n) → ℂ) :
    genPoly (opTensor P) w =
      ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2, P a b *
        ((∏ i : Fin n, if a i = 1 then w (Fin.castAdd n i) else 1) *
          ∏ i : Fin n, if b i = 1 then w (Fin.natAdd n i) else 1) := by
  unfold genPoly
  rw [← (appEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Fin.prod_univ_add]
  simp only [appEquiv, Equiv.coe_fn_mk, opTensor, Fin.append_left, Fin.append_right]

/-- The generating polynomial at the origin is the all-zero entry. -/
lemma genPoly_zero {m : ℕ} (ψ : Tensor m) : genPoly ψ (fun _ => 0) = ψ (fun _ => 0) := by
  unfold genPoly
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · rw [Finset.prod_eq_one]
    · ring
    · intro a _
      simp
  · intro v _ hv
    have : ∃ a, v a ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨a, ha⟩ := this
    have ha1 : v a = 1 := by
      revert ha
      generalize v a = u
      fin_cases u <;> simp
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha1]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sign `(-1)^b` of a bit, as a real number. -/
noncomputable def sgn (b : Fin 2) : ℝ := if b = 1 then -1 else 1

lemma abs_sgn (b : Fin 2) : |sgn b| = 1 := by
  unfold sgn
  split_ifs <;> simp

lemma neg_one_pow_sum {n : ℕ} (y a : Fin n → Fin 2) :
    (-1 : ℂ) ^ (∑ i, (y i).val * (a i).val) =
      ∏ i, if a i = 1 then ((sgn (y i) : ℝ) : ℂ) else 1 := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  generalize a i = u
  generalize y i = v
  fin_cases u <;> fin_cases v <;> simp [sgn]

/-- Matrix elements of `P` in the Hadamard basis are values of the generating polynomial of
`P` at a point with coordinates `±1`. -/
lemma hadamard_entry {n : ℕ} (P : QubitMatrix n) (x y : Fin n → Fin 2) :
    (hadamardN n * P * hadamardN n) y x =
      (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) ^ 2 *
        genPoly (opTensor P) (fun c =>
          ((Fin.append (fun i => sgn (y i)) (fun i => sgn (x i)) c : ℝ) : ℂ)) := by
  rw [genPoly_opTensor]
  simp only [Fin.append_left, Fin.append_right]
  simp only [Matrix.mul_apply, hadamardN, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have h1 := neg_one_pow_sum y a
  have h2 := neg_one_pow_sum x b
  have h3 : (∑ i, (b i).val * (x i).val) = ∑ i, (x i).val * (b i).val :=
    Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)
  rw [h3, h1, h2]
  ring

end LY5

open LY5 in
theorem solution {n : ℕ} (P : QubitMatrix n) (hreal : ∀ x y, (P x y).im = 0) (r : ℝ)
    (hr : 1 < r) (hLY : IsLY r (opTensor P)) (hP00 : 0 < (P 0 0).re) :
    ∀ x y, ((hadamardN n * P * hadamardN n) y x).im = 0 ∧
      0 < ((hadamardN n * P * hadamardN n) y x).re := by
  intro x y
  set u : Fin (n + n) → ℝ := Fin.append (fun i => sgn (y i)) (fun i => sgn (x i)) with hu
  have hu1 : ∀ c, |u c| = 1 := by
    intro c
    refine Fin.addCases (fun i => ?_) (fun i => ?_) c
    · show |Fin.append (fun i => sgn (y i)) (fun i => sgn (x i)) (Fin.castAdd n i)| = 1
      rw [Fin.append_left]
      exact abs_sgn _
    · show |Fin.append (fun i => sgn (y i)) (fun i => sgn (x i)) (Fin.natAdd n i)| = 1
      rw [Fin.append_right]
      exact abs_sgn _
  -- the generating polynomial restricted to the real segment `t ↦ t u`
  set G : ℝ → ℝ := fun t => ∑ v : Fin (n + n) → Fin 2,
    (opTensor P v).re * ∏ c, (if v c = 1 then t * u c else 1) with hG
  have hGeq : ∀ t : ℝ,
      genPoly (opTensor P) (fun c => ((t * u c : ℝ) : ℂ)) = ((G t : ℝ) : ℂ) := by
    intro t
    simp only [genPoly, hG, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    congr 1
    · apply Complex.ext
      · simp
      · simp [opTensor, hreal]
    · refine Finset.prod_congr rfl (fun c _ => ?_)
      split_ifs <;> simp
  have hGcont : Continuous G := by
    apply continuous_finsetSum
    intro v _
    apply Continuous.mul continuous_const
    apply continuous_finsetProd
    intro c _
    split_ifs
    · fun_prop
    · fun_prop
  have hG0 : G 0 = (P 0 0).re := by
    have h := hGeq 0
    simp only [zero_mul, Complex.ofReal_zero] at h
    rw [genPoly_zero] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re] at h'
    rw [← h']
    rfl
  have hGne : ∀ t ∈ Set.Icc (0 : ℝ) 1, G t ≠ 0 := by
    intro t ht hGt
    have hz : ∀ c, ‖((t * u c : ℝ) : ℂ)‖ < r := by
      intro c
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hu1 c, mul_one,
        abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hr
    have := hLY.2.2 (fun c => ((t * u c : ℝ) : ℂ)) hz
    rw [hGeq t, hGt, Complex.ofReal_zero] at this
    exact this rfl
  have hG1 : 0 < G 1 := by
    by_contra hneg
    push Not at hneg
    have hsub := intermediate_value_Icc' (zero_le_one' ℝ) hGcont.continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (G 1) (G 0) := ⟨hneg, by rw [hG0]; exact hP00.le⟩
    obtain ⟨t, ht, hGt⟩ := hsub hmem
    exact hGne t ht hGt
  have hentry : (hadamardN n * P * hadamardN n) y x =
      ((((Real.sqrt 2)⁻¹ ^ n) ^ 2 * G 1 : ℝ) : ℂ) := by
    rw [hadamard_entry]
    have h1 := hGeq 1
    simp only [one_mul] at h1
    rw [← hu, h1]
    push_cast
    ring
  rw [hentry, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  apply mul_pos _ hG1
  apply pow_pos
  apply pow_pos
  positivity
