-- Prove2me | solution 1 for XiaoAffineDiag.controlled_hadamard_frame
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:43:14.742494+00:00
-- url     : https://prove2.me/submissions/43cac50d-04cd-4be0-9f2d-24c54f2d9fd3

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_a8.hex_40.Def_XiaoAffineDiag_onQubit

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix XiaoAffineDiag

namespace CHF

variable {n : ℕ}

lemma bits_add_self (a : Bits n) : a + a = 0 := by
  funext j
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize a j = t
  fin_cases t <;> rfl

lemma bits_eq_add_comm (u v a : Bits n) : (u = v + a) ↔ (v = u + a) := by
  constructor
  · rintro rfl; rw [add_assoc, bits_add_self, add_zero]
  · rintro rfl; rw [add_assoc, bits_add_self, add_zero]

/-- monomial matrices -/
def Mono (a : Bits n) (f : Bits n → ℂ) : Op n := fun u v => if u = v + a then f v else 0

lemma Mono_mul (a b : Bits n) (f g : Bits n → ℂ) :
    Mono a f * Mono b g = Mono (a + b) (fun v => f (v + b) * g v) := by
  ext u v
  simp only [Mono, Matrix.mul_apply]
  rw [Finset.sum_eq_single (v + b)]
  · simp only [if_true]
    by_cases h : u = v + (a + b)
    · rw [if_pos h, if_pos (by rw [h]; abel)]
    · rw [if_neg h, if_neg (by intro h'; exact h (by rw [h']; abel))]; ring
  · intro w _ hw; simp [hw]
  · simp

lemma Mono_ct (a : Bits n) (f : Bits n → ℂ) :
    (Mono a f)ᴴ = Mono a (fun v => star (f (v + a))) := by
  ext u v
  simp only [Mono, Matrix.conjTranspose_apply]
  by_cases h : u = v + a
  · rw [if_pos h, if_pos ((bits_eq_add_comm u v a).mp h), h]
  · rw [if_neg h, if_neg (fun h' => h ((bits_eq_add_comm u v a).mpr h')), star_zero]

lemma Mono_smul (c : ℂ) (a : Bits n) (f : Bits n → ℂ) :
    c • Mono a f = Mono a (fun v => c * f v) := by
  ext u v; simp only [Mono, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma diagonal_eq_Mono (d : Bits n → ℂ) : Matrix.diagonal d = Mono 0 d := by
  ext u v; simp only [Mono, Matrix.diagonal_apply, add_zero]
  by_cases h : u = v
  · subst h; simp
  · simp [h]

lemma xz_eq_Mono (x z : Bits n) : xMat x * zMat z = Mono x (fun v => signOf (z ⬝ᵥ v)) := by
  ext u v
  simp only [Mono, xMat, zMat, Matrix.mul_diagonal]
  split_ifs <;> simp

lemma pauliMat_eq (p : PauliString n) :
    pauliMat p = Mono p.x (fun v => Complex.I ^ p.phase.val * signOf (p.z ⬝ᵥ v)) := by
  rw [pauliMat, xz_eq_Mono, Mono_smul]

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma signOf_zero : signOf 0 = 1 := by simp [signOf]

lemma signOf_one : signOf 1 = -1 := by simp [signOf]

lemma signOf_add (a b : ZMod 2) : signOf (a + b) = signOf a * signOf b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [signOf_zero, signOf_one, show (1 : ZMod 2) + 1 = 0 from rfl]

lemma signOf_star (b : ZMod 2) : star (signOf b) = signOf b := by
  rcases zmod2_cases b with rfl | rfl <;> simp [signOf_zero, signOf_one]

lemma signOf_mul_self (b : ZMod 2) : signOf b * signOf b = 1 := by
  rcases zmod2_cases b with rfl | rfl <;> simp [signOf_zero, signOf_one]

lemma signOf_eq_exp (b : ZMod 2) : signOf b = Complex.exp (((Real.pi * (b.val : ℝ)) : ℝ) * Complex.I) := by
  rcases zmod2_cases b with rfl | rfl
  · simp [signOf_zero]
  · rw [signOf_one, ZMod.val_one]
    push_cast
    rw [mul_one, Complex.exp_pi_mul_I]

lemma Mono_conj (a b : Bits n) (F G : Bits n → ℂ) :
    Mono a F * Mono b G * (Mono a F)ᴴ =
      Mono b (fun v => F (v + a + b) * G (v + a) * star (F (v + a))) := by
  rw [Mono_mul, Mono_ct, Mono_mul]
  have hab : a + b + a = b := by
    rw [add_comm a b, add_assoc, bits_add_self, add_zero]
  rw [hab]

lemma diag_conj (d : Bits n → ℂ) (a : Bits n) (f : Bits n → ℂ) :
    Mono 0 d * Mono a f * (Mono 0 d)ᴴ = Mono a (fun v => d (v + a) * f v * star (d v)) := by
  rw [Mono_mul, Mono_ct, Mono_mul]
  simp only [zero_add, add_zero]

/-- the diagonal phase `exp(2πi P(y)/8)` -/
noncomputable def dP (P : Bits n → ℤ) (y : Bits n) : ℂ :=
  Complex.exp (((2 * Real.pi * (P y : ℝ) / 8 : ℝ) : ℂ) * Complex.I)

lemma dP_star (P : Bits n → ℤ) (y : Bits n) :
    star (dP P y) = Complex.exp (-(((2 * Real.pi * (P y : ℝ) / 8 : ℝ) : ℂ) * Complex.I)) := by
  rw [dP, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma dP_mul_star (P : Bits n → ℤ) (y : Bits n) : dP P y * star (dP P y) = 1 := by
  rw [dP_star, dP, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

lemma dP_unitary (P : Bits n → ℤ) :
    Matrix.diagonal (dP P) ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  exact dP_mul_star P y

lemma second_diff (P : Bits n → ℤ) (y x x' : Bits n) (m t : ℤ) (w : Bits n)
    (h : P (y + x + x') - P (y + x) - P (y + x') + P y = m + 4 * ((w ⬝ᵥ y).val : ℤ) + 8 * t) :
    dP P (y + x') * star (dP P (y + x + x')) * star (dP P y) * dP P (y + x) =
      Complex.exp (((-(2 * Real.pi * (m : ℝ) / 8)) : ℝ) * Complex.I) * signOf (w ⬝ᵥ y) := by
  rw [dP_star, dP_star]
  simp only [dP]
  rw [signOf_eq_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hR : ((P (y + x + x') : ℝ) - P (y + x) - P (y + x') + P y) =
      (m : ℝ) + 4 * ((w ⬝ᵥ y).val : ℝ) + 8 * (t : ℝ) := by exact_mod_cast h
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(((w ⬝ᵥ y).val : ℤ)) - t, ?_⟩
  have e1 : ((2 * Real.pi * (P (y + x') : ℝ) / 8 : ℝ) : ℂ) * Complex.I +
      -(((2 * Real.pi * (P (y + x + x') : ℝ) / 8 : ℝ) : ℂ) * Complex.I) +
      -(((2 * Real.pi * (P y : ℝ) / 8 : ℝ) : ℂ) * Complex.I) +
      ((2 * Real.pi * (P (y + x) : ℝ) / 8 : ℝ) : ℂ) * Complex.I =
      ((-(2 * Real.pi / 8) * ((P (y + x + x') : ℝ) - P (y + x) - P (y + x') + P y) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, hR]
  push_cast
  ring

lemma I_pow_star (k : ℕ) : Complex.I ^ k * star (Complex.I ^ k) = 1 := by
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  simp

lemma diag3_crit (P : Bits n → ℤ)
    (hP : ∀ x x' : Bits n, ∃ m : ℤ, ∃ w : Bits n, ∀ y, ∃ t : ℤ,
      P (y + x + x') - P (y + x) - P (y + x') + P y = m + 4 * ((w ⬝ᵥ y).val : ℤ) + 8 * t) :
    (⟨Matrix.diagonal (dP P), dP_unitary P⟩ : UG n) ∈ diagLevel n 3 := by
  refine ⟨?_, ?_⟩
  · show ∀ e ∈ pauliGroup n, _ ∈ cliffordLevel n 2
    rintro e ⟨p, hp⟩
    show ∀ e' ∈ pauliGroup n, _ ∈ cliffordLevel n 1
    rintro e' ⟨p', hp'⟩
    obtain ⟨m, w, hw⟩ := hP p.x p'.x
    refine ⟨-(2 * Real.pi * m / 8) + Real.pi * ((p.z ⬝ᵥ p'.x + p'.z ⬝ᵥ p.x).val : ℝ),
      ⟨p'.phase, p'.x, p'.z + w⟩, ?_⟩
    show (Matrix.diagonal (dP P) * (e : Op n) * star (Matrix.diagonal (dP P))) * (e' : Op n) *
      star (Matrix.diagonal (dP P) * (e : Op n) * star (Matrix.diagonal (dP P))) = _
    rw [hp, hp', Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, diagonal_eq_Mono,
      pauliMat_eq, pauliMat_eq, pauliMat_eq, diag_conj, Mono_conj, Mono_smul]
    congr 1
    funext v
    obtain ⟨t, ht⟩ := hw v
    have hsd := second_diff P v p.x p'.x m t w ht
    have e1 : v + p.x + p'.x + p.x = v + p'.x := by
      rw [add_assoc, add_comm p'.x p.x, ← add_assoc, add_assoc v p.x p.x, bits_add_self, add_zero]
    have e2 : v + p.x + p.x = v := by rw [add_assoc, bits_add_self, add_zero]
    simp only [e1, e2]
    rw [star_mul', star_mul', star_mul', star_star, signOf_star]
    have hs1 : signOf (p.z ⬝ᵥ (v + p.x + p'.x)) * signOf (p.z ⬝ᵥ (v + p.x)) = signOf (p.z ⬝ᵥ p'.x) := by
      rw [dotProduct_add p.z (v + p.x) p'.x, signOf_add, mul_comm (signOf (p.z ⬝ᵥ (v + p.x))),
        mul_assoc, signOf_mul_self, mul_one]
    have hs2 : signOf (p'.z ⬝ᵥ (v + p.x)) = signOf (p'.z ⬝ᵥ v) * signOf (p'.z ⬝ᵥ p.x) := by
      rw [dotProduct_add, signOf_add]
    have hs3 : signOf ((p'.z + w) ⬝ᵥ v) = signOf (p'.z ⬝ᵥ v) * signOf (w ⬝ᵥ v) := by
      rw [add_dotProduct, signOf_add]
    have hexp : Complex.exp (((-(2 * Real.pi * m / 8) + Real.pi * ((p.z ⬝ᵥ p'.x + p'.z ⬝ᵥ p.x).val : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(2 * Real.pi * (m : ℝ) / 8)) : ℝ) * Complex.I) *
          (signOf (p.z ⬝ᵥ p'.x) * signOf (p'.z ⬝ᵥ p.x)) := by
      rw [← signOf_add, signOf_eq_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hI := I_pow_star p.phase.val
    rw [hs3, hexp]
    calc dP P (v + p'.x) * (Complex.I ^ p.phase.val * signOf (p.z ⬝ᵥ (v + p.x + p'.x))) *
          star (dP P (v + p.x + p'.x)) * (Complex.I ^ p'.phase.val * signOf (p'.z ⬝ᵥ (v + p.x))) *
          (star (dP P v) * (star (Complex.I ^ p.phase.val) * signOf (p.z ⬝ᵥ (v + p.x))) * dP P (v + p.x))
        = (dP P (v + p'.x) * star (dP P (v + p.x + p'.x)) * star (dP P v) * dP P (v + p.x)) *
          (Complex.I ^ p.phase.val * star (Complex.I ^ p.phase.val)) *
          (signOf (p.z ⬝ᵥ (v + p.x + p'.x)) * signOf (p.z ⬝ᵥ (v + p.x))) *
          (Complex.I ^ p'.phase.val * signOf (p'.z ⬝ᵥ (v + p.x))) := by ring
      _ = _ := by
          rw [hsd, hI, hs1, hs2]
          ring
  · intro u v huv
    exact Matrix.diagonal_apply_ne _ huv

section Steane

instance decHam : DecidablePred IsHammingWord := fun x => by
  unfold IsHammingWord; infer_instance

lemma sb_apply (b : ZMod 2) (x : Bits 7) :
    steaneBasis b x = if IsHammingWord x ∧ (∑ j, x j) = b then ((Real.sqrt 8 : ℂ))⁻¹ else 0 := by
  by_cases h : IsHammingWord x ∧ (∑ j, x j) = b
  · simp only [steaneBasis, h, and_self, if_true]
  · simp only [steaneBasis, h, if_false]

lemma signOf_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    signOf (∑ i ∈ s, f i) = ∏ i ∈ s, signOf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signOf_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, signOf_add, ih]

lemma had_apply (a b : ZMod 2) : hadamard1 a b = ((Real.sqrt 2 : ℂ))⁻¹ * signOf (a * b) := by
  unfold hadamard1
  congr 1
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [signOf_zero, signOf_one]

lemma H_entry (u x : Bits 7) :
    transversal hadamard1 u x = ((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * signOf (u ⬝ᵥ x) := by
  simp only [transversal, had_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, dotProduct, signOf_sum]

set_option maxRecDepth 1000000 in
lemma cs_even : ∀ u : Bits 7,
    (∑ x : Bits 7, (if IsHammingWord x ∧ (∑ j, x j) = 0 then (if u ⬝ᵥ x = 0 then (1:ℤ) else -1) else 0))
      = if IsHammingWord u then 8 else 0 := by
  decide

set_option maxRecDepth 1000000 in
lemma cs_odd : ∀ u : Bits 7,
    (∑ x : Bits 7, (if IsHammingWord x ∧ (∑ j, x j) = 1 then (if u ⬝ᵥ x = 0 then (1:ℤ) else -1) else 0))
      = if IsHammingWord u then (if (∑ j, u j) = 0 then 8 else -8) else 0 := by
  decide

lemma sum_cast (u : Bits 7) (b : ZMod 2) :
    (∑ x : Bits 7, transversal hadamard1 u x * steaneBasis b x) =
      ((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * ((Real.sqrt 8 : ℂ))⁻¹ *
        ((∑ x : Bits 7, (if IsHammingWord x ∧ (∑ j, x j) = b then
          (if u ⬝ᵥ x = 0 then (1:ℤ) else -1) else 0) : ℤ) : ℂ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [H_entry, sb_apply]
  by_cases h : IsHammingWord x ∧ (∑ j, x j) = b
  · rw [if_pos h, if_pos h]
    unfold signOf
    split_ifs <;> push_cast <;> ring
  · rw [if_neg h, if_neg h]; ring

lemma sqrt2_facts : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 ∧ ((Real.sqrt 2 : ℂ)) ≠ 0 := by
  constructor
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  · exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'

lemma pow7_eight : ((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * 8 = ((Real.sqrt 2 : ℂ))⁻¹ := by
  obtain ⟨h2, h0⟩ := sqrt2_facts
  field_simp
  rw [show ((Real.sqrt 2 : ℂ)) ^ 6 = (((Real.sqrt 2 : ℂ)) ^ 2) ^ 3 by ring, h2]
  norm_num

lemma H_sb0 : transversal hadamard1 *ᵥ steaneBasis 0 =
    ((Real.sqrt 2 : ℂ))⁻¹ • (steaneBasis 0 + steaneBasis 1) := by
  funext u
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_cast, cs_even u]
  simp only [Pi.smul_apply, Pi.add_apply, sb_apply, smul_eq_mul]
  by_cases hu : IsHammingWord u
  · rcases zmod2_cases (∑ j, u j) with h | h
    · simp only [hu, h, true_and, if_true, show (0 : ZMod 2) ≠ 1 by decide, if_false, add_zero]
      push_cast
      rw [show ((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * ((Real.sqrt 8 : ℂ))⁻¹ * 8 =
        (((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * 8) * ((Real.sqrt 8 : ℂ))⁻¹ by ring, pow7_eight]
    · simp only [hu, h, true_and, if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false, zero_add]
      push_cast
      rw [show ((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * ((Real.sqrt 8 : ℂ))⁻¹ * 8 =
        (((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * 8) * ((Real.sqrt 8 : ℂ))⁻¹ by ring, pow7_eight]
  · simp [hu]

lemma H_sb1 : transversal hadamard1 *ᵥ steaneBasis 1 =
    ((Real.sqrt 2 : ℂ))⁻¹ • (steaneBasis 0 - steaneBasis 1) := by
  funext u
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_cast, cs_odd u]
  simp only [Pi.smul_apply, Pi.sub_apply, sb_apply, smul_eq_mul]
  by_cases hu : IsHammingWord u
  · rcases zmod2_cases (∑ j, u j) with h | h
    · simp only [hu, h, true_and, if_true, show (0 : ZMod 2) ≠ 1 by decide, if_false, sub_zero]
      push_cast
      rw [show ((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * ((Real.sqrt 8 : ℂ))⁻¹ * 8 =
        (((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * 8) * ((Real.sqrt 8 : ℂ))⁻¹ by ring, pow7_eight]
    · simp only [hu, h, true_and, if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false, zero_sub]
      push_cast
      rw [show ((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * ((Real.sqrt 8 : ℂ))⁻¹ * -8 =
        -((((Real.sqrt 2 : ℂ))⁻¹ ^ 7 * 8) * ((Real.sqrt 8 : ℂ))⁻¹) by ring, pow7_eight]
      ring
  · simp [hu]

lemma trig_facts :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.cos (Real.pi / 8) : ℂ) + (Real.sin (Real.pi / 8) : ℂ)) =
      (Real.cos (Real.pi / 8) : ℂ) ∧
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.cos (Real.pi / 8) : ℂ) - (Real.sin (Real.pi / 8) : ℂ)) =
      (Real.sin (Real.pi / 8) : ℂ) := by
  have hc : Real.cos (Real.pi / 8) = (Real.sqrt 2 / 2) * (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) := by
    have := Real.cos_sub (Real.pi / 8) (Real.pi / 4)
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, show Real.pi / 8 - Real.pi / 4 = -(Real.pi / 8) by ring,
      Real.cos_neg] at this
    linarith
  have hs : Real.sin (Real.pi / 8) = (Real.sqrt 2 / 2) * (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8)) := by
    have := Real.sin_sub (Real.pi / 4) (Real.pi / 8)
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, show Real.pi / 4 - Real.pi / 8 = Real.pi / 8 by ring] at this
    linarith
  obtain ⟨h2, h0⟩ := sqrt2_facts
  have hinv : ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [h2]
  constructor
  · rw [hinv]; exact_mod_cast hc.symm
  · rw [hinv]; exact_mod_cast hs.symm

lemma H_steaneH : transversal hadamard1 *ᵥ steaneH = steaneH := by
  unfold steaneH
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, H_sb0, H_sb1]
  obtain ⟨hA, hB⟩ := trig_facts
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (steaneBasis 0 u) * hA + (steaneBasis 1 u) * hB

lemma transversal_mul {m : ℕ} (A B : Matrix (ZMod 2) (ZMod 2) ℂ) :
    transversal (n := m) (A * B) = transversal A * transversal B := by
  ext u v
  simp only [transversal, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma had_ct : hadamard1ᴴ = hadamard1 := by
  ext a b
  simp only [Matrix.conjTranspose_apply, had_apply, star_mul', mul_comm b a]
  congr 1
  · simp [Complex.star_def, ← Complex.ofReal_inv]
  · exact signOf_star _

lemma kct_eq : kGate1ᴴ = hadamard1 * sGate1ᴴ := by
  rw [kGate1, Matrix.conjTranspose_mul, had_ct]

set_option maxRecDepth 100000 in
lemma wt_even : ∀ u : Bits 7, IsHammingWord u → (∑ j, u j) = 0 →
    (Finset.univ.filter (fun j => u j ≠ 0)).card % 4 = 0 := by decide

set_option maxRecDepth 100000 in
lemma wt_odd : ∀ u : Bits 7, IsHammingWord u → (∑ j, u j) = 1 →
    (Finset.univ.filter (fun j => u j ≠ 0)).card % 4 = 3 := by decide

lemma negI_pow (k : ℕ) : (-Complex.I) ^ k = (-Complex.I) ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul]
  have : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; simp
  rw [this, one_pow, one_mul]

lemma S_steaneH : transversal (n := 7) sGate1ᴴ *ᵥ steaneH =
    ((Real.cos (Real.pi / 8) : ℂ)) • steaneBasis 0 + (Complex.I * (Real.sin (Real.pi / 8) : ℂ)) • steaneBasis 1 := by
  funext u
  have hdiag : ∀ x : Bits 7, transversal (n := 7) sGate1ᴴ u x =
      if u = x then (-Complex.I) ^ (Finset.univ.filter (fun j => u j ≠ 0)).card else 0 := by
    intro x
    simp only [transversal, sGate1, Matrix.diagonal_conjTranspose, Matrix.diagonal_apply]
    by_cases hux : u = x
    · subst hux
      simp only [if_true, Pi.star_apply]
      have hst : ∀ a : ZMod 2, star (if a = 0 then (1:ℂ) else Complex.I) = if a = 0 then 1 else -Complex.I := by
        intro a; split_ifs <;> simp [Complex.star_def]
      simp only [hst]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    · rw [if_neg hux]
      obtain ⟨j, hj⟩ : ∃ j, u j ≠ x j := by
        by_contra hc; push_neg at hc; exact hux (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp only [Matrix.mulVec, dotProduct, hdiag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  simp only [steaneH, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sb_apply]
  by_cases hu : IsHammingWord u
  · rcases zmod2_cases (∑ j, u j) with h | h
    · have hw := wt_even u hu h
      rw [negI_pow, hw]
      simp only [hu, h, true_and, if_true, show (0 : ZMod 2) ≠ 1 by decide, if_false]
      ring
    · have hw := wt_odd u hu h
      rw [negI_pow, hw]
      simp only [hu, h, true_and, if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false]
      have : (-Complex.I) ^ 3 = Complex.I := by
        rw [pow_succ, pow_two]; simp
      rw [this]; ring
  · simp [hu]

lemma K_steaneH : transversal kGate1ᴴ *ᵥ steaneH =
    Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) • steaneTdagPlus := by
  rw [kct_eq, transversal_mul, ← Matrix.mulVec_mulVec, S_steaneH, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, H_sb0, H_sb1]
  have e1 : (Real.cos (Real.pi / 8) : ℂ) + Complex.I * (Real.sin (Real.pi / 8) : ℂ) =
      Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have e2 : (Real.cos (Real.pi / 8) : ℂ) - Complex.I * (Real.sin (Real.pi / 8) : ℂ) =
      Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) * Complex.exp (-(Real.pi * Complex.I / 4)) := by
    rw [← Complex.exp_add, show ((Real.pi / 8 : ℝ) : ℂ) * Complex.I + -(Real.pi * Complex.I / 4) =
      ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  funext u
  simp only [steaneTdagPlus, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination ((Real.sqrt 2 : ℂ))⁻¹ * (steaneBasis 0 u) * e1 + ((Real.sqrt 2 : ℂ))⁻¹ * (steaneBasis 1 u) * e2

/-- the parity phase polynomial -/
def Ppar (y : Bits 7) : ℤ := -(((∑ j, y j : ZMod 2)).val : ℤ)

lemma par_add (y x : Bits 7) : (∑ j, (y + x) j) = (∑ j, y j) + ∑ j, x j := by
  simp only [Pi.add_apply, Finset.sum_add_distrib]

lemma abc_check : ∀ a b c : ZMod 2, ∃ t : Fin 3,
    -(((a + b + c).val : ℤ)) + (a + b).val + (a + c).val - a.val =
      (if b = 1 ∧ c = 1 then 2 else 0) + 4 * (if b = 1 ∧ c = 1 then (a.val : ℤ) else 0) +
        8 * ((t.val : ℤ) - 1) := by decide

lemma Ppar_crit : ∀ x x' : Bits 7, ∃ m : ℤ, ∃ w : Bits 7, ∀ y, ∃ t : ℤ,
    Ppar (y + x + x') - Ppar (y + x) - Ppar (y + x') + Ppar y = m + 4 * ((w ⬝ᵥ y).val : ℤ) + 8 * t := by
  intro x x'
  refine ⟨if (∑ j, x j) = 1 ∧ (∑ j, x' j) = 1 then 2 else 0,
    if (∑ j, x j) = 1 ∧ (∑ j, x' j) = 1 then (fun _ => 1) else 0, fun y => ?_⟩
  obtain ⟨t, ht⟩ := abc_check (∑ j, y j) (∑ j, x j) (∑ j, x' j)
  refine ⟨(t.val : ℤ) - 1, ?_⟩
  have hw : ((if (∑ j, x j) = 1 ∧ (∑ j, x' j) = 1 then (fun _ => (1 : ZMod 2)) else 0) ⬝ᵥ y).val =
      if (∑ j, x j) = 1 ∧ (∑ j, x' j) = 1 then (∑ j, y j).val else 0 := by
    split_ifs
    · simp [dotProduct]
    · simp
  simp only [Ppar, par_add]
  rw [hw]
  push_cast
  split_ifs at ht ⊢ <;> linarith

lemma D7_steane :
    Matrix.diagonal (dP Ppar) *ᵥ steanePlus = steaneTdagPlus := by
  funext u
  rw [Matrix.mulVec_diagonal]
  simp only [steanePlus, steaneTdagPlus, Pi.smul_apply, Pi.add_apply, smul_eq_mul, sb_apply]
  by_cases hu : IsHammingWord u
  · rcases zmod2_cases (∑ j, u j) with h | h
    · have hd : dP Ppar u = 1 := by
        simp only [dP, Ppar, h, ZMod.val_zero]
        simp
      simp only [hu, h, true_and, if_true, show (0 : ZMod 2) ≠ 1 by decide, if_false, hd]
      ring
    · have hd : dP Ppar u = Complex.exp (-(Real.pi * Complex.I / 4)) := by
        simp only [dP, Ppar, h, ZMod.val_one]
        congr 1
        push_cast
        ring
      simp only [hu, h, true_and, if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false, hd]
      ring
  · simp [hu]

end Steane

section Part2

def P2 (y : Bits 2) : ℤ := -((y 0).val : ℤ) + 2 * (y 0).val * (y 1).val

lemma P2_check : ∀ x x' : Bits 2, ∃ m : Fin 8, ∃ w : Bits 2, ∀ y : Bits 2, ∃ t : Fin 5,
    P2 (y + x + x') - P2 (y + x) - P2 (y + x') + P2 y =
      (m.val : ℤ) + 4 * ((w ⬝ᵥ y).val : ℤ) + 8 * ((t.val : ℤ) - 2) := by
  unfold P2; decide

lemma P2_crit : ∀ x x' : Bits 2, ∃ m : ℤ, ∃ w : Bits 2, ∀ y, ∃ t : ℤ,
    P2 (y + x + x') - P2 (y + x) - P2 (y + x') + P2 y = m + 4 * ((w ⬝ᵥ y).val : ℤ) + 8 * t := by
  intro x x'
  obtain ⟨m, w, h⟩ := P2_check x x'
  exact ⟨m.val, w, fun y => by obtain ⟨t, ht⟩ := h y; exact ⟨(t.val : ℤ) - 2, ht⟩⟩

lemma diag_P2 : Matrix.diagonal (dP P2) =
    (diagGenMat 3 {(0 : Fin 2)})ᴴ * diagGenMat 2 {(0 : Fin 2), 1} := by
  unfold diagGenMat
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  rw [Pi.star_apply, Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
  simp only [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, dP, P2]
  congr 1
  simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast]
  push_cast
  ring

lemma zmod2_add_self (q : ZMod 2) : q + q = 0 := by
  rcases zmod2_cases q with rfl | rfl <;> rfl

lemma cnot_unitary {m : ℕ} (c t : Fin m) (hct : c ≠ t) :
    cnotGate c t ∈ Matrix.unitaryGroup (Bits m) ℂ := by
  have hc : (unitBits t : Bits m) c = 0 := by
    simp [unitBits, Pi.single_apply, hct]
  have flip_c : ∀ w : Bits m, (w + w c • unitBits t) c = w c := by
    intro w; simp [hc]
  have flip_flip : ∀ w : Bits m, (w + w c • unitBits t) + (w + w c • unitBits t) c • unitBits t = w := by
    intro w; rw [flip_c, add_assoc, ← add_smul, zmod2_add_self, zero_smul, add_zero]
  have eq_flip : ∀ u w : Bits m, (u = w + w c • unitBits t) ↔ (w = u + u c • unitBits t) := by
    intro u w
    constructor
    · intro h; rw [h, flip_flip]
    · intro h; rw [h, flip_flip]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cnotGate, Matrix.one_apply]
  simp only [eq_flip u, eq_flip v]
  rw [Finset.sum_eq_single (u + u c • unitBits t)]
  · simp only [if_true, one_mul]
    by_cases huv : u = v
    · subst huv; simp
    · have : ¬ (u + u c • unitBits t = v + v c • unitBits t) := by
        intro h
        apply huv
        have := congrArg (fun w => w + w c • unitBits t) h
        simp only [flip_flip] at this
        exact this
      simp [this, huv]
  · intro w _ hw; simp [hw]
  · simp

lemma part2 : ∃ U ∈ adGroup 2 3, (U : Op 2) =
    (diagGenMat 3 {(0 : Fin 2)})ᴴ * diagGenMat 2 {(0 : Fin 2), 1} * cnotGate 0 1 := by
  refine ⟨⟨Matrix.diagonal (dP P2), dP_unitary P2⟩ * ⟨cnotGate 0 1, cnot_unitary 0 1 (by decide)⟩, ?_, ?_⟩
  · apply Subgroup.mul_mem
    · exact Subgroup.subset_closure (Or.inr (diag3_crit P2 P2_crit))
    · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨0, 1, by decide, rfl⟩))
  · show Matrix.diagonal (dP P2) * cnotGate 0 1 = _
    rw [diag_P2]

end Part2

section Tens

def tens {m : ℕ} (G : Fin m → Matrix (ZMod 2) (ZMod 2) ℂ) : Op m := fun u v => ∏ j, G j (u j) (v j)

lemma tens_mul {m : ℕ} (G G' : Fin m → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tens G * tens G' = tens (fun j => G j * G' j) := by
  ext u v
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma tens_ct {m : ℕ} (G : Fin m → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tens G)ᴴ = tens (fun j => (G j)ᴴ) := by
  ext u v
  simp only [tens, Matrix.conjTranspose_apply, Complex.star_def, map_prod]

lemma tens_smul {m : ℕ} (c : ℂ) (G : Fin m → Matrix (ZMod 2) (ZMod 2) ℂ) :
    c • tens G = Matrix.of (fun u v => c * tens G u v) := by
  ext u v; rfl

lemma onQubit_eq {m : ℕ} (k : Fin m) (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    onQubit k A = tens (fun j => if j = k then A else 1) := by
  ext u v
  simp only [onQubit, tens]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  split_ifs <;> simp_all [Matrix.one_apply]

def sig (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ := fun s t => if s = t + a then signOf (b * t) else 0

lemma xz_tens {m : ℕ} (x z : Bits m) : xMat x * zMat z = tens (fun j => sig (x j) (z j)) := by
  rw [xz_eq_Mono]
  ext u v
  simp only [Mono, tens, sig]
  rw [Finset.prod_ite_zero]
  by_cases h : u = v + x
  · rw [if_pos h, if_pos (fun j _ => by rw [h]; rfl)]
    simp only [dotProduct, signOf_sum]
  · rw [if_neg h, if_neg]
    intro hall
    exact h (funext fun j => hall j (Finset.mem_univ j))

lemma sum_zmod2 (f : ZMod 2 → ℂ) : ∑ x, f x = f 0 + f 1 := by
  have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [this, Finset.sum_pair (by decide)]

lemma K_apply (a b : ZMod 2) :
    kGate1 a b = (if a = 0 then 1 else Complex.I) * (((Real.sqrt 2 : ℂ))⁻¹ * signOf (a * b)) := by
  rw [kGate1, sGate1, Matrix.diagonal_mul, had_apply]

lemma Kct_apply (a b : ZMod 2) :
    kGate1ᴴ a b = (if b = 0 then 1 else -Complex.I) * (((Real.sqrt 2 : ℂ))⁻¹ * signOf (b * a)) := by
  rw [Matrix.conjTranspose_apply, K_apply, star_mul', star_mul', signOf_star]
  congr 1
  · split_ifs <;> simp [Complex.star_def]
  · congr 1
    simp [Complex.star_def, ← Complex.ofReal_inv]

lemma zm_facts : (1 : ZMod 2) + 1 = 0 ∧ (0 : ZMod 2) + 1 = 1 ∧ (1 : ZMod 2) + 0 = 1 ∧ (0 : ZMod 2) ≠ 1 ∧
    (1 : ZMod 2) ≠ 0 := by decide

lemma sq2inv' : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by
  obtain ⟨h2, h0⟩ := sqrt2_facts
  rw [inv_pow, h2]; norm_num

lemma sq2inv3 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 3 = ((Real.sqrt 2 : ℂ))⁻¹ * (1 / 2) := by
  rw [pow_succ, sq2inv']; ring

lemma kt00 : kGate1ᴴ * sig 0 0 * kGate1 = (1 : ℂ) • sig 0 0 := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := zm_facts
  ext s t
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp only [Matrix.mul_apply, sum_zmod2, Kct_apply, K_apply, sig, Matrix.smul_apply, smul_eq_mul,
      z1, z2, z3, z4, z5, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, if_true, if_false,
      signOf_zero, signOf_one, eq_self_iff_true, Ne, not_false_eq_true]
  all_goals (try ring_nf)
  all_goals (try simp only [sq2inv', Complex.I_sq])
  all_goals (try ring_nf)

lemma kt01 : kGate1ᴴ * sig 0 1 * kGate1 = (1 : ℂ) • sig 1 0 := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := zm_facts
  ext s t
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp only [Matrix.mul_apply, sum_zmod2, Kct_apply, K_apply, sig, Matrix.smul_apply, smul_eq_mul,
      z1, z2, z3, z4, z5, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, if_true, if_false,
      signOf_zero, signOf_one, eq_self_iff_true, Ne, not_false_eq_true]
  all_goals (try ring_nf)
  all_goals (try simp only [sq2inv', Complex.I_sq])
  all_goals (try ring_nf)

lemma kt10 : kGate1ᴴ * sig 1 0 * kGate1 = Complex.I • sig 1 1 := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := zm_facts
  ext s t
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp only [Matrix.mul_apply, sum_zmod2, Kct_apply, K_apply, sig, Matrix.smul_apply, smul_eq_mul,
      z1, z2, z3, z4, z5, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, if_true, if_false,
      signOf_zero, signOf_one, eq_self_iff_true, Ne, not_false_eq_true]
  all_goals (try ring_nf)
  all_goals (try simp only [sq2inv', Complex.I_sq])
  all_goals (try ring_nf)

lemma kt11 : kGate1ᴴ * sig 1 1 * kGate1 = (-Complex.I) • sig 0 1 := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := zm_facts
  ext s t
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp only [Matrix.mul_apply, sum_zmod2, Kct_apply, K_apply, sig, Matrix.smul_apply, smul_eq_mul,
      z1, z2, z3, z4, z5, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, if_true, if_false,
      signOf_zero, signOf_one, eq_self_iff_true, Ne, not_false_eq_true]
  all_goals (try ring_nf)
  all_goals (try simp only [sq2inv', Complex.I_sq])
  all_goals (try ring_nf)

lemma expq_pos : Complex.exp (Real.pi * Complex.I / 4) =
    ((Real.sqrt 2 : ℂ))⁻¹ + ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I := by
  rw [show (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  obtain ⟨h2, h0⟩ := sqrt2_facts
  have : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℂ))⁻¹ := by
    push_cast; field_simp; rw [h2]
  rw [this]

lemma expq_neg : Complex.exp (-(Real.pi * Complex.I / 4)) =
    ((Real.sqrt 2 : ℂ))⁻¹ - ((Real.sqrt 2 : ℂ))⁻¹ * Complex.I := by
  rw [show -((Real.pi : ℂ) * Complex.I / 4) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  obtain ⟨h2, h0⟩ := sqrt2_facts
  have : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℂ))⁻¹ := by
    push_cast; field_simp; rw [h2]
  push_cast
  rw [show ((Real.sqrt 2 : ℂ)) / 2 = ((Real.sqrt 2 : ℂ))⁻¹ by
    field_simp; rw [h2]]
  ring

noncomputable def Mmat : Matrix (ZMod 2) (ZMod 2) ℂ := fun a b =>
  if a = b then 0 else (if a = 0 then Complex.exp (-(Real.pi * Complex.I / 4))
    else Complex.exp (Real.pi * Complex.I / 4))

lemma KHK : kGate1ᴴ * hadamard1 * kGate1 = Mmat := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := zm_facts
  ext s t
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    simp only [Matrix.mul_apply, sum_zmod2, Kct_apply, K_apply, sig, 
      z1, z2, z3, z4, z5, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul, if_true, if_false,
      signOf_zero, signOf_one, eq_self_iff_true, Ne, not_false_eq_true, had_apply, Mmat, expq_pos, expq_neg]
  all_goals (try ring_nf)
  all_goals (try simp only [sq2inv', sq2inv3, Complex.I_sq])
  all_goals (try ring_nf)

lemma ktable (a b : ZMod 2) : ∃ (ϕ : ℝ) (a' b' : ZMod 2),
    kGate1ᴴ * sig a b * kGate1 = Complex.exp (ϕ * Complex.I) • sig a' b' := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · exact ⟨0, 0, 0, by rw [kt00]; simp⟩
  · exact ⟨0, 1, 0, by rw [kt01]; simp⟩
  · refine ⟨Real.pi / 2, 1, 1, ?_⟩
    rw [kt10]
    congr 1
    rw [show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  · refine ⟨-(Real.pi / 2), 0, 1, ?_⟩
    rw [kt11]
    congr 1
    rw [show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -(Real.pi / 2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

lemma part4 : ∀ (n : ℕ) (d : Fin n) (P : PauliString n), ∃ (ϕ : ℝ) (P' : PauliString n),
    (onQubit d kGate1)ᴴ * pauliMat P * onQubit d kGate1 =
      Complex.exp (ϕ * Complex.I) • pauliMat P' := by
  intro n d P
  obtain ⟨ϕ, a', b', hk⟩ := ktable (P.x d) (P.z d)
  refine ⟨ϕ, ⟨P.phase, Function.update P.x d a', Function.update P.z d b'⟩, ?_⟩
  simp only [pauliMat]
  rw [onQubit_eq, tens_ct, xz_tens, xz_tens, Matrix.mul_smul, Matrix.smul_mul, tens_mul, tens_mul,
    smul_comm (Complex.exp (ϕ * Complex.I))]
  congr 1
  ext u v
  simp only [tens, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d)]
  simp only [if_true, Function.update_self]
  rw [hk]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 1
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hjd : j ≠ d := Finset.ne_of_mem_erase hj
  simp only [hjd, if_false, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    Function.update_of_ne hjd]

lemma sig00 : sig 0 0 = 1 := by
  ext s t
  simp only [sig, add_zero, zero_mul, signOf_zero, Matrix.one_apply]

lemma KK : kGate1ᴴ * kGate1 = 1 := by
  have := kt00
  rw [sig00, Matrix.mul_one, one_smul] at this
  exact this

lemma bits2_eq (u w : Bits 2) : u = w ↔ u 0 = w 0 ∧ u 1 = w 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext j
    fin_cases j
    · exact h0
    · exact h1

lemma cnot_apply2 (u v : Bits 2) :
    cnotGate 0 1 u v = if u 0 = v 0 ∧ u 1 = v 1 + v 0 then 1 else 0 := by
  simp only [cnotGate]
  congr 1
  rw [bits2_eq]
  simp [unitBits, Pi.single_apply]

lemma part1 : onQubit (1 : Fin 2) kGate1ᴴ * chGate 0 1 * onQubit (1 : Fin 2) kGate1 =
    (diagGenMat 3 {(0 : Fin 2)})ᴴ * diagGenMat 2 {(0 : Fin 2), 1} * cnotGate 0 1 := by
  rw [← diag_P2, chGate, onQubit_eq, onQubit_eq, onQubit_eq, onQubit_eq, onQubit_eq,
    Matrix.mul_add, Matrix.add_mul, tens_mul, tens_mul, tens_mul, tens_mul, tens_mul]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  ext u v
  simp only [Matrix.add_apply, tens, Fin.prod_univ_two]
  simp only [h01, h10, if_true, if_false, Matrix.one_mul, Matrix.mul_one, KK, KHK]
  simp only [Matrix.diagonal_mul, cnot_apply2, dP, P2]
  obtain ⟨z1, z2, z3, z4, z5⟩ := zm_facts
  generalize u 0 = a
  generalize u 1 = b
  generalize v 0 = c
  generalize v 1 = d
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;>
    simp only [proj1, Matrix.diagonal_apply, Matrix.one_apply, Mmat, z1, z2, z3, z4, z5, add_zero, zero_add,
      if_true, if_false, eq_self_iff_true, and_true, true_and, and_false, false_and, Ne, not_false_eq_true,
      ZMod.val_zero, ZMod.val_one, mul_zero, zero_mul, mul_one, one_mul, Nat.cast_zero, Nat.cast_one,
      Int.cast_zero, Int.cast_one]
  all_goals first
    | (simp; done)
    | (congr 1; push_cast; ring)

end Tens

end CHF

open CHF in
theorem solution :
    (onQubit (1 : Fin 2) kGate1ᴴ * chGate 0 1 * onQubit (1 : Fin 2) kGate1 =
        (diagGenMat 3 {(0 : Fin 2)})ᴴ * diagGenMat 2 {(0 : Fin 2), 1} * cnotGate 0 1 ∧
      ∃ U ∈ adGroup 2 3, (U : Op 2) =
        (diagGenMat 3 {(0 : Fin 2)})ᴴ * diagGenMat 2 {(0 : Fin 2), 1} * cnotGate 0 1) ∧
    (transversal hadamard1 *ᵥ steaneH = steaneH ∧
      (∃ θ : ℝ, transversal kGate1ᴴ *ᵥ steaneH = Complex.exp (θ * Complex.I) • steaneTdagPlus) ∧
      ∃ D ∈ diagLevel 7 3, (D : Op 7) *ᵥ steanePlus = steaneTdagPlus) ∧
    (∀ (n : ℕ) (d : Fin n) (P : PauliString n), ∃ (ϕ : ℝ) (P' : PauliString n),
      (onQubit d kGate1)ᴴ * pauliMat P * onQubit d kGate1 =
        Complex.exp (ϕ * Complex.I) • pauliMat P') :=
  ⟨⟨part1, part2⟩, ⟨H_steaneH, ⟨Real.pi / 8, K_steaneH⟩,
    ⟨⟨Matrix.diagonal (dP Ppar), dP_unitary Ppar⟩, diag3_crit Ppar Ppar_crit, D7_steane⟩⟩, part4⟩
