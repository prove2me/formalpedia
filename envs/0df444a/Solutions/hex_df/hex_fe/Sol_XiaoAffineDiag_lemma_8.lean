-- Prove2me | solution 1 for XiaoAffineDiag.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:55:01.9801+00:00
-- url     : https://prove2.me/submissions/e688eac2-c972-4f76-816d-003c596bf9d9

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_25.hex_c8.Def_XiaoAffineDiag_cliffordLevel
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_38.hex_80.Def_XiaoAffineDiag_feedforwardOp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix XiaoAffineDiag

namespace L8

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

lemma I_pow_star (k : ℕ) : Complex.I ^ k * star (Complex.I ^ k) = 1 := by
  rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
  simp


lemma diag3_gen (d : Bits n → ℂ) (hd : ∀ y, d y * star (d y) = 1)
    (hP : ∀ x x' : Bits n, ∃ φ : ℝ, ∃ w : Bits n, ∀ y,
      d (y + x') * star (d (y + x + x')) * star (d y) * d (y + x) =
        Complex.exp (φ * Complex.I) * signOf (w ⬝ᵥ y))
    (hU : Matrix.diagonal d ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    (⟨Matrix.diagonal d, hU⟩ : UG n) ∈ diagLevel n 3 := by
  refine ⟨?_, ?_⟩
  · show ∀ e ∈ pauliGroup n, _ ∈ cliffordLevel n 2
    rintro e ⟨p, hp⟩
    show ∀ e' ∈ pauliGroup n, _ ∈ cliffordLevel n 1
    rintro e' ⟨p', hp'⟩
    obtain ⟨φ, w, hw⟩ := hP p.x p'.x
    refine ⟨φ + Real.pi * ((p.z ⬝ᵥ p'.x + p'.z ⬝ᵥ p.x).val : ℝ),
      ⟨p'.phase, p'.x, p'.z + w⟩, ?_⟩
    show (Matrix.diagonal d * (e : Op n) * star (Matrix.diagonal d)) * (e' : Op n) *
      star (Matrix.diagonal d * (e : Op n) * star (Matrix.diagonal d)) = _
    rw [hp, hp', Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, diagonal_eq_Mono,
      pauliMat_eq, pauliMat_eq, pauliMat_eq, diag_conj, Mono_conj, Mono_smul]
    congr 1
    funext v
    have hsd := hw v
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
    have hexp : Complex.exp (((φ + Real.pi * ((p.z ⬝ᵥ p'.x + p'.z ⬝ᵥ p.x).val : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (φ * Complex.I) * (signOf (p.z ⬝ᵥ p'.x) * signOf (p'.z ⬝ᵥ p.x)) := by
      rw [← signOf_add, signOf_eq_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hI := I_pow_star p.phase.val
    rw [hs3, hexp]
    calc d (v + p'.x) * (Complex.I ^ p.phase.val * signOf (p.z ⬝ᵥ (v + p.x + p'.x))) *
          star (d (v + p.x + p'.x)) * (Complex.I ^ p'.phase.val * signOf (p'.z ⬝ᵥ (v + p.x))) *
          (star (d v) * (star (Complex.I ^ p.phase.val) * signOf (p.z ⬝ᵥ (v + p.x))) * d (v + p.x))
        = (d (v + p'.x) * star (d (v + p.x + p'.x)) * star (d v) * d (v + p.x)) *
          (Complex.I ^ p.phase.val * star (Complex.I ^ p.phase.val)) *
          (signOf (p.z ⬝ᵥ (v + p.x + p'.x)) * signOf (p.z ⬝ᵥ (v + p.x))) *
          (Complex.I ^ p'.phase.val * signOf (p'.z ⬝ᵥ (v + p.x))) := by ring
      _ = _ := by
          rw [hsd, hI, hs1, hs2]
          ring
  · intro u v huv
    exact Matrix.diagonal_apply_ne _ huv

lemma zm_facts : (1 : ZMod 2) + 1 = 0 ∧ (0 : ZMod 2) + 1 = 1 ∧ (1 : ZMod 2) + 0 = 1 ∧ (0 : ZMod 2) ≠ 1 ∧
    (1 : ZMod 2) ≠ 0 := by decide

lemma unit_inv_eq {z w : ℂ} (hz : z * star z = 1) (hzw : z * w = 1) : w = star z := by
  have : star z * (z * w) = star z * 1 := by rw [hzw]
  rw [← mul_assoc, mul_comm (star z) z, hz, one_mul, mul_one] at this
  exact this

lemma sq_of_delta {m : ℕ} (dj : Bits m → ℂ) (v : Bits m) (c : ℂ)
    (w : Bits m) (h : ∀ y, dj (y + v) * star (dj y) = c * signOf (w ⬝ᵥ y)) :
    star c = c * signOf (w ⬝ᵥ v) := by
  have h0 := h 0
  have h1 := h v
  rw [zero_add, dotProduct_zero, signOf_zero, mul_one] at h0
  rw [bits_add_self] at h1
  calc star c = star (dj v * star (dj 0)) := by rw [h0]
    _ = dj 0 * star (dj v) := by rw [star_mul', star_star, mul_comm]
    _ = c * signOf (w ⬝ᵥ v) := h1

lemma bits_eq4 {m : ℕ} (p q r : Bits m) : p + q + r + (q + r) = p := by
  funext i; simp only [Pi.add_apply]
  generalize p i = x; generalize q i = y; generalize r i = z
  revert x y z; decide

/-- the controlled-diagonal second-difference computation -/
lemma ctrl_case {m : ℕ} (dj : Bits m → ℂ) (a : Bits m) (hu : ∀ y, dj y * star (dj y) = 1)
    (hinv : ∀ y, dj y * dj (y + a) = 1)
    (hδ : ∀ v, ∃ c : ℂ, ∃ w : Bits m, c * star c = 1 ∧ ∀ y, dj (y + v) * star (dj y) = c * signOf (w ⬝ᵥ y))
    (t t' : ZMod 2) (v v' : Bits m) :
    ∃ (K : ℂ) (β : ZMod 2) (w : Bits m), K * star K = 1 ∧ ∀ (s₀ : ZMod 2) (y : Bits m),
      (if s₀ + t' = 0 then 1 else dj (y + v')) * star (if s₀ + t + t' = 0 then 1 else dj (y + v + v')) *
        star (if s₀ = 0 then 1 else dj y) * (if s₀ + t = 0 then 1 else dj (y + v)) =
        K * signOf (β * s₀) * signOf (w ⬝ᵥ y) := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := zm_facts
  have hstar : ∀ z, star (dj z) = dj (z + a) := fun z => (unit_inv_eq (hu z) (hinv z)).symm
  have hsd : ∀ (x y : Bits m), signOf (x ⬝ᵥ y) * signOf (x ⬝ᵥ y) = 1 := fun x y => signOf_mul_self _
  rcases zmod2_cases t with rfl | rfl <;> rcases zmod2_cases t' with rfl | rfl
  · -- (0,0)
    obtain ⟨c, w, hc, h⟩ := hδ v
    refine ⟨1, w ⬝ᵥ v', 0, by simp, fun s₀ y => ?_⟩
    rcases zmod2_cases s₀ with rfl | rfl
    · simp [signOf_zero]
    · simp only [z5, add_zero, if_false, zero_dotProduct, signOf_zero, mul_one, one_mul]
      have e1 := h y
      have e2 := h (y + v')
      rw [show y + v' + v = y + v + v' by abel] at e2
      calc dj (y + v') * star (dj (y + v + v')) * star (dj y) * dj (y + v)
          = (dj (y + v) * star (dj y)) * star (dj (y + v + v') * star (dj (y + v'))) := by
            rw [star_mul', star_star]; try ring
        _ = c * signOf (w ⬝ᵥ y) * star (c * signOf (w ⬝ᵥ (y + v'))) := by rw [e1, e2]
        _ = (c * star c) * (signOf (w ⬝ᵥ y) * signOf (w ⬝ᵥ y)) * signOf (w ⬝ᵥ v') := by
            rw [star_mul', signOf_star, dotProduct_add, signOf_add]; ring
        _ = signOf (w ⬝ᵥ v') := by rw [hc, signOf_mul_self]; ring
  · -- (0,1)
    obtain ⟨c, w, hc, h⟩ := hδ v
    have hsq := sq_of_delta dj v c w h
    refine ⟨star c * signOf (w ⬝ᵥ v'), w ⬝ᵥ (v + v'), w, ?_, fun s₀ y => ?_⟩
    · rw [star_mul', star_star, signOf_star]
      calc star c * signOf (w ⬝ᵥ v') * (c * signOf (w ⬝ᵥ v')) = (c * star c) * (signOf (w ⬝ᵥ v') * signOf (w ⬝ᵥ v')) := by ring
        _ = 1 := by rw [hc, signOf_mul_self, one_mul]
    rcases zmod2_cases s₀ with rfl | rfl
    · simp only [zero_add, z4, if_false, if_true, star_one, mul_one, mul_zero, signOf_zero]
      have e2 := h (y + v')
      rw [show y + v' + v = y + v + v' by abel] at e2
      calc dj (y + v') * star (dj (y + v + v')) = star (dj (y + v + v') * star (dj (y + v'))) := by
            rw [star_mul', star_star]; try ring
        _ = star c * signOf (w ⬝ᵥ v') * signOf (w ⬝ᵥ y) := by
            rw [e2, star_mul', signOf_star, dotProduct_add, signOf_add]; ring
    · simp only [z1, add_zero, z5, if_false, if_true, star_one, one_mul, mul_one]
      have e1 := h y
      calc star (dj y) * dj (y + v) = dj (y + v) * star (dj y) := by ring
        _ = c * signOf (w ⬝ᵥ y) := e1
        _ = star c * signOf (w ⬝ᵥ v') * signOf (w ⬝ᵥ (v + v')) * signOf (w ⬝ᵥ y) := by
            rw [hsq, dotProduct_add, signOf_add]
            calc c * signOf (w ⬝ᵥ y) = c * (signOf (w ⬝ᵥ v) * signOf (w ⬝ᵥ v)) * (signOf (w ⬝ᵥ v') * signOf (w ⬝ᵥ v')) * signOf (w ⬝ᵥ y) := by
                  rw [signOf_mul_self, signOf_mul_self]; ring
              _ = _ := by ring
  · -- (1,0)
    obtain ⟨c, w, hc, h⟩ := hδ v'
    have hsq := sq_of_delta dj v' c w h
    refine ⟨star c * signOf (w ⬝ᵥ v), w ⬝ᵥ (v + v'), w, ?_, fun s₀ y => ?_⟩
    · rw [star_mul', star_star, signOf_star]
      calc star c * signOf (w ⬝ᵥ v) * (c * signOf (w ⬝ᵥ v)) = (c * star c) * (signOf (w ⬝ᵥ v) * signOf (w ⬝ᵥ v)) := by ring
        _ = 1 := by rw [hc, signOf_mul_self, one_mul]
    rcases zmod2_cases s₀ with rfl | rfl
    · simp only [zero_add, add_zero, z4, z5, if_false, if_true, star_one, mul_one, one_mul, mul_zero,
        signOf_zero]
      have e2 := h (y + v)
      calc star (dj (y + v + v')) * dj (y + v) = star (dj (y + v + v') * star (dj (y + v))) := by
            rw [star_mul', star_star]; try ring
        _ = star c * signOf (w ⬝ᵥ v) * signOf (w ⬝ᵥ y) := by
            rw [e2, star_mul', signOf_star, dotProduct_add, signOf_add]; ring
    · simp only [z1, add_zero, z5, if_false, if_true, star_one, one_mul, mul_one]
      have e1 := h y
      calc dj (y + v') * star (dj y) = c * signOf (w ⬝ᵥ y) := e1
        _ = star c * signOf (w ⬝ᵥ v) * signOf (w ⬝ᵥ (v + v')) * signOf (w ⬝ᵥ y) := by
            rw [hsq, dotProduct_add, signOf_add]
            calc c * signOf (w ⬝ᵥ y) = c * (signOf (w ⬝ᵥ v') * signOf (w ⬝ᵥ v')) * (signOf (w ⬝ᵥ v) * signOf (w ⬝ᵥ v)) * signOf (w ⬝ᵥ y) := by
                  rw [signOf_mul_self, signOf_mul_self]; ring
              _ = _ := by ring
  · -- (1,1)
    obtain ⟨c, w, hc, h⟩ := hδ (v + v' + a)
    refine ⟨c * signOf (w ⬝ᵥ (v + a)), w ⬝ᵥ (v' + a), w, ?_, fun s₀ y => ?_⟩
    · rw [star_mul', signOf_star]
      calc c * signOf (w ⬝ᵥ (v + a)) * (star c * signOf (w ⬝ᵥ (v + a))) = (c * star c) * (signOf (w ⬝ᵥ (v + a)) * signOf (w ⬝ᵥ (v + a))) := by ring
        _ = 1 := by rw [hc, signOf_mul_self, one_mul]
    rcases zmod2_cases s₀ with rfl | rfl
    · simp only [zero_add, z1, z5, if_false, if_true, star_one, mul_one, one_mul, mul_zero, signOf_zero]
      have e := h (y + v + a)
      have harg : y + v + a + (v + v' + a) = y + v' := by
        funext i; simp only [Pi.add_apply]
        generalize y i = p; generalize v i = q; generalize v' i = r; generalize a i = s
        revert p q r s; decide
      rw [harg] at e
      have hdv : dj (y + v) = star (dj (y + v + a)) := by
        rw [hstar, add_assoc, bits_add_self, add_zero]
      calc dj (y + v') * dj (y + v) = dj (y + v') * star (dj (y + v + a)) := by rw [hdv]
        _ = c * signOf (w ⬝ᵥ (y + v + a)) := e
        _ = c * signOf (w ⬝ᵥ (v + a)) * signOf (w ⬝ᵥ y) := by
            rw [show y + v + a = y + (v + a) by abel, dotProduct_add, signOf_add]; ring
    · simp only [z1, add_zero, z5, if_false, if_true, star_one, one_mul, mul_one, zero_add]
      have e := h (y + v + v')
      have harg : y + v + v' + (v + v' + a) = y + a := by
        funext i; simp only [Pi.add_apply]
        generalize y i = p; generalize v i = q; generalize v' i = r; generalize a i = s
        revert p q r s; decide
      rw [harg] at e
      calc star (dj (y + v + v')) * star (dj y) = dj (y + a) * star (dj (y + v + v')) := by
            rw [hstar y]; ring
        _ = c * signOf (w ⬝ᵥ (y + v + v')) := e
        _ = c * signOf (w ⬝ᵥ (v + a)) * signOf (w ⬝ᵥ (v' + a)) * signOf (w ⬝ᵥ y) := by
            have hva : signOf (w ⬝ᵥ (v + a)) * signOf (w ⬝ᵥ (v' + a)) = signOf (w ⬝ᵥ (v + v')) := by
              rw [← signOf_add, ← dotProduct_add]
              congr 2
              funext i; simp only [Pi.add_apply]
              generalize v i = q; generalize v' i = r; generalize a i = s
              revert q r s; decide
            rw [mul_assoc c, hva, show y + v + v' = y + (v + v') by abel, dotProduct_add, signOf_add]; ring

section Split
variable {nA nB : ℕ}

lemma splitA_append (a : Bits nA) (b : Bits nB) : splitA (Fin.append a b) = a := by
  funext i; simp [splitA, Fin.append_left]

lemma splitB_append (a : Bits nA) (b : Bits nB) : splitB (Fin.append a b) = b := by
  funext j; simp [splitB, Fin.append_right]

lemma append_split (u : Bits (nA + nB)) : Fin.append (splitA u) (splitB u) = u := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp [splitA, Fin.append_left]
  · simp [splitB, Fin.append_right]

def splitEquiv : Bits (nA + nB) ≃ Bits nA × Bits nB where
  toFun u := (splitA u, splitB u)
  invFun p := Fin.append p.1 p.2
  left_inv u := append_split u
  right_inv p := by simp [splitA_append, splitB_append]

lemma split_eq_iff (u v : Bits (nA + nB)) : u = v ↔ splitA u = splitA v ∧ splitB u = splitB v := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [← append_split u, ← append_split v, h1, h2]

lemma splitA_add (u v : Bits (nA + nB)) : splitA (u + v) = splitA u + splitA v := rfl
lemma splitB_add (u v : Bits (nA + nB)) : splitB (u + v) = splitB u + splitB v := rfl

lemma dot_split (W u : Bits (nA + nB)) : W ⬝ᵥ u = splitA W ⬝ᵥ splitA u + splitB W ⬝ᵥ splitB u := by
  simp only [dotProduct, Fin.sum_univ_add, splitA, splitB]

/-- block-diagonal operators controlled by register `A` -/
def BD (G : Bits nA → Op nB) : Op (nA + nB) :=
  fun u v => if splitA u = splitA v then G (splitA u) (splitB u) (splitB v) else 0

lemma sum_split (f : Bits (nA + nB) → ℂ) :
    ∑ w, f w = ∑ a : Bits nA, ∑ b : Bits nB, f (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv splitEquiv _ _ (fun w => by simp [splitEquiv, append_split])).trans rfl

lemma BD_mul (G G' : Bits nA → Op nB) : BD G * BD G' = BD (fun x => G x * G' x) := by
  ext u v
  simp only [BD, Matrix.mul_apply]
  rw [sum_split, Finset.sum_eq_single (splitA u)]
  · simp only [splitA_append, splitB_append, if_true]
    by_cases h : splitA u = splitA v
    · simp only [h, if_true]
    · simp only [h, if_false, mul_zero, Finset.sum_const_zero]
  · intro a _ ha
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [splitA_append, if_neg (Ne.symm ha), zero_mul]
  · simp

lemma BD_one : BD (fun _ : Bits nA => (1 : Op nB)) = 1 := by
  ext u v
  simp only [BD, Matrix.one_apply, split_eq_iff u v]
  by_cases h1 : splitA u = splitA v <;> by_cases h2 : splitB u = splitB v <;> simp [h1, h2]

lemma BD_eq_one (G : Bits nA → Op nB) (hG : ∀ x, G x = 1) : BD G = 1 := by
  rw [show G = fun _ => 1 from funext hG, BD_one]


lemma xMat_eq_Mono {m : ℕ} (a : Bits m) : xMat a = Mono a (fun _ => 1) := by
  ext u v; simp only [xMat, Mono]

lemma xMat_mul {m : ℕ} (a b : Bits m) : xMat a * xMat b = xMat (a + b) := by
  rw [xMat_eq_Mono, xMat_eq_Mono, xMat_eq_Mono, Mono_mul, mul_one]

lemma xMat_zero {m : ℕ} : xMat (0 : Bits m) = 1 := by
  ext u v; simp [xMat, Matrix.one_apply]

lemma xMat_unitary {m : ℕ} (a : Bits m) : xMat a ∈ Matrix.unitaryGroup (Bits m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, xMat_eq_Mono, Mono_ct, Mono_mul,
    bits_add_self]
  ext u v
  simp [Mono, Matrix.one_apply]

lemma BDx_mul (c₁ c₂ : Bits nA → Bits nB) :
    BD (fun x => xMat (c₁ x)) * BD (fun x => xMat (c₂ x)) = BD (fun x => xMat (c₁ x + c₂ x)) := by
  rw [BD_mul]; simp only [xMat_mul]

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


lemma unitBits_natAdd_A (t : Fin nB) : splitA (unitBits (Fin.natAdd nA t) : Bits (nA + nB)) = 0 := by
  funext i
  simp only [splitA, unitBits, Pi.zero_apply]
  rw [Pi.single_apply, if_neg]
  intro h
  exact absurd h (by simp [Fin.ext_iff, Fin.castAdd, Fin.natAdd]; omega)

lemma unitBits_natAdd_B (t : Fin nB) : splitB (unitBits (Fin.natAdd nA t) : Bits (nA + nB)) = unitBits t := by
  funext j
  simp only [splitB, unitBits]
  by_cases h : j = t
  · subst h; simp
  · rw [Pi.single_apply, if_neg, Pi.single_apply, if_neg h]
    intro h'
    apply h
    apply Fin.ext
    have := congrArg Fin.val h'
    simpa [Fin.natAdd] using this

lemma cnot_BD (p : Fin nA) (t : Fin nB) :
    cnotGate (Fin.castAdd nB p) (Fin.natAdd nA t) = BD (fun x => xMat (x p • unitBits t)) := by
  ext u v
  simp only [cnotGate, BD, xMat]
  have h1 : splitA (v (Fin.castAdd nB p) • unitBits (Fin.natAdd nA t) : Bits (nA + nB)) = 0 := by
    rw [show splitA (v (Fin.castAdd nB p) • unitBits (Fin.natAdd nA t) : Bits (nA + nB)) =
      v (Fin.castAdd nB p) • splitA (unitBits (Fin.natAdd nA t) : Bits (nA + nB)) from rfl,
      unitBits_natAdd_A, smul_zero]
  have h2 : splitB (v (Fin.castAdd nB p) • unitBits (Fin.natAdd nA t) : Bits (nA + nB)) =
      splitA v p • unitBits t := by
    rw [show splitB (v (Fin.castAdd nB p) • unitBits (Fin.natAdd nA t) : Bits (nA + nB)) =
      v (Fin.castAdd nB p) • splitB (unitBits (Fin.natAdd nA t) : Bits (nA + nB)) from rfl,
      unitBits_natAdd_B]
    rfl
  have key : (u = v + v (Fin.castAdd nB p) • unitBits (Fin.natAdd nA t)) ↔
      (splitA u = splitA v ∧ splitB u = splitB v + splitA u p • unitBits t) := by
    rw [split_eq_iff, splitA_add, splitB_add, h1, h2, add_zero]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨ha, by rw [hb, ha]⟩
    · rintro ⟨ha, hb⟩; exact ⟨ha, by rw [hb, ha]⟩
  by_cases hc : u = v + v (Fin.castAdd nB p) • unitBits (Fin.natAdd nA t)
  · obtain ⟨ha, hb⟩ := key.mp hc
    rw [if_pos hc, if_pos ha, if_pos hb]
  · rw [if_neg hc]
    by_cases ha : splitA u = splitA v
    · rw [if_pos ha, if_neg (fun hb => hc (key.mpr ⟨ha, hb⟩))]
    · rw [if_neg ha]

lemma castAdd_ne_natAdd (p : Fin nA) (t : Fin nB) : Fin.castAdd nB p ≠ Fin.natAdd nA t := by
  intro h
  have := congrArg Fin.val h
  simp [Fin.castAdd, Fin.natAdd] at this
  omega

lemma affine_single (p : Fin nA) (T : Finset (Fin nB)) :
    ∃ A ∈ affineGroup (nA + nB), (A : Op (nA + nB)) = BD (fun x => xMat (x p • ∑ t ∈ T, unitBits t)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, one_mem _, ?_⟩
    simp only [Finset.sum_empty, smul_zero, xMat_zero, BD_one]
    rfl
  | insert t T ht ih =>
    obtain ⟨A, hA, hAe⟩ := ih
    refine ⟨⟨cnotGate (Fin.castAdd nB p) (Fin.natAdd nA t),
      cnot_unitary _ _ (castAdd_ne_natAdd p t)⟩ * A, ?_, ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr ⟨_, _, castAdd_ne_natAdd p t, rfl⟩)) hA
    · show cnotGate (Fin.castAdd nB p) (Fin.natAdd nA t) * (A : Op (nA + nB)) = _
      rw [hAe, cnot_BD, BDx_mul]
      simp only [Finset.sum_insert ht, smul_add]

lemma bits_sum_unit (a : Bits nB) : a = ∑ t ∈ Finset.univ.filter (fun t => a t ≠ 0), unitBits t := by
  funext i
  rw [Finset.sum_apply]
  simp only [unitBits, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_cases (a i) with h | h <;> simp [h]

lemma affine_lin (S : Finset (Fin nA)) (a : Bits nB) :
    ∃ A ∈ affineGroup (nA + nB), (A : Op (nA + nB)) = BD (fun x => xMat ((∑ p ∈ S, x p) • a)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, one_mem _, ?_⟩
    simp only [Finset.sum_empty, zero_smul, xMat_zero, BD_one]
    rfl
  | insert p S hp ih =>
    obtain ⟨A, hA, hAe⟩ := ih
    obtain ⟨A₁, hA₁, hA₁e⟩ := affine_single (nB := nB) p (Finset.univ.filter (fun t => a t ≠ 0))
    refine ⟨A₁ * A, Subgroup.mul_mem _ hA₁ hA, ?_⟩
    show (A₁ : Op (nA + nB)) * (A : Op (nA + nB)) = _
    rw [hA₁e, hAe, BDx_mul, ← bits_sum_unit]
    simp only [Finset.sum_insert hp, add_smul]

lemma affine_BD (L₀ : Bits nA) (a : Bits nB) :
    ∃ A ∈ affineGroup (nA + nB), (A : Op (nA + nB)) = BD (fun x => xMat ((L₀ ⬝ᵥ x) • a)) := by
  classical
  obtain ⟨A, hA, hAe⟩ := affine_lin (Finset.univ.filter (fun p => L₀ p ≠ 0)) a
  refine ⟨A, hA, ?_⟩
  rw [hAe]
  congr 1
  funext x
  congr 2
  rw [dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases zmod2_cases (L₀ p) with h | h <;> simp [h]

lemma unit_exp (K : ℂ) (hK : K * star K = 1) : ∃ φ : ℝ, K = Complex.exp (φ * Complex.I) := by
  refine ⟨Complex.arg K, ?_⟩
  have hn : ‖K‖ = 1 := by
    have h1 : (Complex.normSq K : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, mul_comm]; exact hK
    have h2 : Complex.normSq K = 1 := by exact_mod_cast h1
    have h3 : ‖K‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact h2
    have h4 := norm_nonneg K
    nlinarith
  have := Complex.norm_mul_exp_arg_mul_I K
  rw [hn] at this
  push_cast at this
  rw [one_mul] at this
  exact this.symm

lemma D2_props {m : ℕ} (Dj : UG m) (hDj : Dj ∈ diagLevel m 2) :
    (Dj : Op m) = Matrix.diagonal (fun y => (Dj : Op m) y y) ∧
    (∀ y, (Dj : Op m) y y * star ((Dj : Op m) y y) = 1) ∧
    (∀ v, ∃ c : ℂ, ∃ w : Bits m, c * star c = 1 ∧
      ∀ y, (Dj : Op m) (y + v) (y + v) * star ((Dj : Op m) y y) = c * signOf (w ⬝ᵥ y)) := by
  obtain ⟨hcl, hdiag⟩ := hDj
  set dj : Bits m → ℂ := fun y => (Dj : Op m) y y with hdj
  have hD : (Dj : Op m) = Matrix.diagonal dj := by
    ext u v
    by_cases h : u = v
    · subst h; simp [hdj]
    · rw [hdiag u v h, Matrix.diagonal_apply_ne _ h]
  have hu : ∀ y, dj y * star (dj y) = 1 := by
    intro y
    have h1 := (Matrix.mem_unitaryGroup_iff).mp Dj.2
    rw [hD, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal] at h1
    have := congrFun (congrFun h1 y) y
    simpa using this
  refine ⟨hD, hu, fun v => ?_⟩
  have he : (⟨xMat v, xMat_unitary v⟩ : UG m) ∈ pauliGroup m := by
    refine ⟨⟨0, v, 0⟩, ?_⟩
    show xMat v = pauliMat ⟨0, v, 0⟩
    rw [pauliMat]
    have : zMat (0 : Bits m) = 1 := by
      ext a b; simp [zMat, Matrix.diagonal_apply, Matrix.one_apply, signOf_zero]
    simp [this]
  obtain ⟨φ, p, hp⟩ := hcl _ he
  have hcoe : (Dj : Op m) * xMat v * star (Dj : Op m) = Complex.exp (φ * Complex.I) • pauliMat p := hp
  rw [hD, Matrix.star_eq_conjTranspose, diagonal_eq_Mono, xMat_eq_Mono, diag_conj, pauliMat_eq,
    Mono_smul] at hcoe
  have hpx : p.x = v := by
    by_contra hne
    have := congrFun (congrFun hcoe v) 0
    simp only [Mono, zero_add, if_true] at this
    rw [if_neg (fun h => hne h.symm)] at this
    have h0 : dj v * 1 * star (dj 0) ≠ 0 := by
      intro h
      have h1 := hu v
      have h2 := hu 0
      rw [mul_one] at h
      have : (dj v * star (dj v)) * (dj 0 * star (dj 0)) = 0 := by
        calc (dj v * star (dj v)) * (dj 0 * star (dj 0)) = (dj v * star (dj 0)) * (star (dj v) * dj 0) := by ring
          _ = 0 := by rw [h, zero_mul]
      rw [h1, h2] at this; norm_num at this
    exact h0 this
  refine ⟨Complex.exp (φ * Complex.I) * Complex.I ^ p.phase.val, p.z, ?_, fun y => ?_⟩
  · have h1 : Complex.exp (↑φ * Complex.I) * star (Complex.exp (↑φ * Complex.I)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_ofReal]
    have h2 := I_pow_star p.phase.val
    rw [star_mul']
    calc Complex.exp (↑φ * Complex.I) * Complex.I ^ p.phase.val *
          (star (Complex.exp (↑φ * Complex.I)) * star (Complex.I ^ p.phase.val))
        = (Complex.exp (↑φ * Complex.I) * star (Complex.exp (↑φ * Complex.I))) *
          (Complex.I ^ p.phase.val * star (Complex.I ^ p.phase.val)) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  · have := congrFun (congrFun hcoe (y + v)) y
    simp only [Mono, hpx, if_true] at this
    rw [mul_one] at this
    rw [this]; ring

lemma cD_mem (L₀ : Bits nA) (Dj : UG nB) (hDj : Dj ∈ diagLevel nB 2) (a : Bits nB)
    (hinv : ∀ y, (Dj : Op nB) y y * (Dj : Op nB) (y + a) (y + a) = 1) :
    ∃ U ∈ diagLevel (nA + nB) 3,
      (U : Op (nA + nB)) = BD (fun x => if L₀ ⬝ᵥ x = 0 then 1 else (Dj : Op nB)) := by
  obtain ⟨hD, hu, hδ⟩ := D2_props Dj hDj
  set dj : Bits nB → ℂ := fun y => (Dj : Op nB) y y with hdj
  set g : Bits (nA + nB) → ℂ := fun u => if L₀ ⬝ᵥ splitA u = 0 then 1 else dj (splitB u) with hg
  have hgu : ∀ u, g u * star (g u) = 1 := by
    intro u; simp only [hg]; split_ifs
    · simp
    · exact hu _
  have hU : Matrix.diagonal g ∈ Matrix.unitaryGroup (Bits (nA + nB)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext u; exact hgu u
  have hP : ∀ x x' : Bits (nA + nB), ∃ φ : ℝ, ∃ w : Bits (nA + nB), ∀ y,
      g (y + x') * star (g (y + x + x')) * star (g y) * g (y + x) =
        Complex.exp (φ * Complex.I) * signOf (w ⬝ᵥ y) := by
    intro x x'
    obtain ⟨K, β, w, hK, hc⟩ := ctrl_case dj a hu hinv hδ (L₀ ⬝ᵥ splitA x) (L₀ ⬝ᵥ splitA x')
      (splitB x) (splitB x')
    obtain ⟨φ, hφ⟩ := unit_exp K hK
    refine ⟨φ, Fin.append (β • L₀) w, fun y => ?_⟩
    have := hc (L₀ ⬝ᵥ splitA y) (splitB y)
    simp only [hg, splitA_add, splitB_add, dotProduct_add]
    rw [this, hφ, dot_split, splitA_append, splitB_append, smul_dotProduct, smul_eq_mul, signOf_add]
    ring
  refine ⟨⟨Matrix.diagonal g, hU⟩, diag3_gen g hgu hP hU, ?_⟩
  show Matrix.diagonal g = _
  ext u v
  simp only [BD, Matrix.diagonal_apply, hg]
  by_cases huv : u = v
  · subst huv
    simp only [if_true]
    split_ifs <;> simp [hdj, Matrix.one_apply]
  · rw [if_neg huv]
    by_cases hA : splitA u = splitA v
    · have hB : splitB u ≠ splitB v := fun hB => huv ((split_eq_iff u v).mpr ⟨hA, hB⟩)
      rw [if_pos hA]
      split_ifs
      · simp [Matrix.one_apply, hB]
      · rw [hD, Matrix.diagonal_apply_ne _ hB]
    · rw [if_neg hA]

lemma list_diag_prod {m : ℕ} : ∀ (k : ℕ) (f : Fin k → Bits m → ℂ),
    (List.ofFn fun j => Matrix.diagonal (f j)).prod = Matrix.diagonal (fun y => ∏ j, f j y) := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [List.ofFn_succ, List.prod_cons, ih (fun j => f j.succ), Matrix.diagonal_mul_diagonal]
    congr 1
    funext y
    rw [Fin.prod_univ_succ]

lemma proj_factor {m : ℕ} (L₀ : Bits m) (b : ZMod 2) :
    ((1 : ℂ) / 2) • ((1 : Op m) + signOf b • zMat L₀) =
      Matrix.diagonal (fun y => if L₀ ⬝ᵥ y = b then 1 else 0) := by
  rw [zMat, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add, ← Matrix.diagonal_smul]
  congr 1
  funext y
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rcases zmod2_cases (L₀ ⬝ᵥ y) with h | h <;> rcases zmod2_cases b with hb | hb <;>
    simp [h, hb, signOf_zero, signOf_one] <;> norm_num

lemma projProd_Z {m k : ℕ} (L : Fin k → Bits m) (l : Fin k → ZMod 2) :
    projProd (fun j => qPauli ReadoutBasis.Z (L j)) l =
      Matrix.diagonal (fun y => if (fun j => L j ⬝ᵥ y) = l then 1 else 0) := by
  unfold projProd
  have : (fun j => ((1 : ℂ) / 2) • ((1 : Op m) + signOf (l j) • qPauli ReadoutBasis.Z (L j))) =
      fun j => Matrix.diagonal (fun y => if L j ⬝ᵥ y = l j then 1 else 0) := by
    funext j; exact proj_factor (L j) (l j)
  rw [this, list_diag_prod]
  congr 1
  funext y
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, Finset.mem_univ, true_implies]
  congr 1
  exact propext ⟨fun h => funext h, fun h j => congrFun h j⟩

lemma ff_eq_BD {k : ℕ} (L : Fin k → Bits nA) (R : (Fin k → ZMod 2) → Op nB) :
    feedforwardOp ReadoutBasis.Z L R = BD (fun x => R (fun j => L j ⬝ᵥ x)) := by
  unfold feedforwardOp
  ext u v
  rw [Matrix.sum_apply]
  simp only [tensorOp, projProd_Z, Matrix.diagonal_apply, BD]
  by_cases hA : splitA u = splitA v
  · simp only [hA, if_true]
    rw [Finset.sum_eq_single (fun j => L j ⬝ᵥ splitA v)]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · simp
  · simp [hA]

lemma inv_of_sq {m : ℕ} (Dj : UG m) (hDj : Dj ∈ diagLevel m 2) (a : Bits m)
    (hsq : (Dj : Op m) * xMat a * ((Dj : Op m) * xMat a) = 1) :
    ∀ y, (Dj : Op m) y y * (Dj : Op m) (y + a) (y + a) = 1 := by
  obtain ⟨hD, hu, hδ⟩ := D2_props Dj hDj
  intro y
  rw [hD, diagonal_eq_Mono, xMat_eq_Mono, Mono_mul, Mono_mul] at hsq
  have h2 := congrFun (congrFun hsq y) y
  have e1 : (0 : Bits m) + a + (0 + a) = 0 := by rw [zero_add, bits_add_self]
  have e2 : y + (0 + a) + a = y := by rw [zero_add, add_assoc, bits_add_self, add_zero]
  have e3 : y + (0 + a) = y + a := by rw [zero_add]
  simp only [Mono, e1, add_zero, if_true, e2, e3, Matrix.one_apply_eq, mul_one] at h2
  rwa [add_assoc y a a, bits_add_self, add_zero] at h2

lemma ad_of_affine {m : ℕ} (A : UG m) (hA : A ∈ affineGroup m) : A ∈ adGroup m 3 :=
  Subgroup.closure_mono (Set.subset_union_left) hA

lemma main_ind (D : UG nB) : ∀ (k : ℕ) (L : Fin k → Bits nA) (xbar : Fin k → Bits nB),
    (∀ l : Fin k → ZMod 2, ∃ E ∈ xdLevel nB 2,
      (E : Op nB) = (D : Op nB) * xMat (∑ j, l j • xbar j) * (D : Op nB)ᴴ) →
    ∃ U ∈ adGroup (nA + nB) 3, (U : Op (nA + nB)) =
      BD (fun x => (D : Op nB) * xMat (∑ j, (L j ⬝ᵥ x) • xbar j) * (D : Op nB)ᴴ) := by
  have hDD : (D : Op nB) * (D : Op nB)ᴴ = 1 := by
    have := (Matrix.mem_unitaryGroup_iff).mp D.2; rwa [Matrix.star_eq_conjTranspose] at this
  have hDD' : (D : Op nB)ᴴ * (D : Op nB) = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').mp D.2; rwa [Matrix.star_eq_conjTranspose] at this
  intro k
  induction k with
  | zero =>
    intro L xbar hR
    refine ⟨1, one_mem _, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, xMat_zero, Matrix.mul_one, hDD, BD_one]
    rfl
  | succ k ih =>
    intro L xbar hR
    have hR' : ∀ l : Fin k → ZMod 2, ∃ E ∈ xdLevel nB 2,
        (E : Op nB) = (D : Op nB) * xMat (∑ j, l j • xbar (Fin.castSucc j)) * (D : Op nB)ᴴ := by
      intro l
      obtain ⟨E, hE, hEe⟩ := hR (Fin.snoc l 0)
      refine ⟨E, hE, ?_⟩
      rw [hEe, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
    obtain ⟨U', hU', hU'e⟩ := ih (fun j => L (Fin.castSucc j)) (fun j => xbar (Fin.castSucc j)) hR'
    obtain ⟨E, hE, hEe⟩ := hR (Pi.single (Fin.last k) 1)
    have hsum : (∑ j, (Pi.single (Fin.last k) (1 : ZMod 2) : Fin (k + 1) → ZMod 2) j • xbar j) =
        xbar (Fin.last k) := by
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    rw [hsum] at hEe
    obtain ⟨Dj, hDj, a, hDja⟩ := hE
    have hsq : (Dj : Op nB) * xMat a * ((Dj : Op nB) * xMat a) = 1 := by
      rw [← hDja, hEe]
      calc (D : Op nB) * xMat (xbar (Fin.last k)) * (D : Op nB)ᴴ *
            ((D : Op nB) * xMat (xbar (Fin.last k)) * (D : Op nB)ᴴ)
          = (D : Op nB) * xMat (xbar (Fin.last k)) * ((D : Op nB)ᴴ * (D : Op nB)) *
            xMat (xbar (Fin.last k)) * (D : Op nB)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDD', Matrix.mul_one, Matrix.mul_assoc (D : Op nB), xMat_mul, bits_add_self,
              xMat_zero, Matrix.mul_one, hDD]
    obtain ⟨UD, hUD, hUDe⟩ := cD_mem (L (Fin.last k)) Dj hDj a (inv_of_sq Dj hDj a hsq)
    obtain ⟨A, hA, hAe⟩ := affine_BD (nB := nB) (L (Fin.last k)) a
    refine ⟨U' * (UD * A), Subgroup.mul_mem _ hU' (Subgroup.mul_mem _
      (Subgroup.subset_closure (Or.inr hUD)) (ad_of_affine A hA)), ?_⟩
    show (U' : Op (nA + nB)) * ((UD : Op (nA + nB)) * (A : Op (nA + nB))) = _
    rw [hU'e, hUDe, hAe, BD_mul, BD_mul]
    congr 1
    funext x
    rw [Fin.sum_univ_castSucc, ← xMat_mul]
    have hlast : (if L (Fin.last k) ⬝ᵥ x = 0 then 1 else (Dj : Op nB)) * xMat ((L (Fin.last k) ⬝ᵥ x) • a) =
        (D : Op nB) * xMat ((L (Fin.last k) ⬝ᵥ x) • xbar (Fin.last k)) * (D : Op nB)ᴴ := by
      rcases zmod2_cases (L (Fin.last k) ⬝ᵥ x) with h | h
      · rw [h, if_pos rfl, zero_smul, zero_smul, xMat_zero, Matrix.mul_one, Matrix.mul_one, hDD]
      · rw [h, if_neg (by decide), one_smul, one_smul, ← hDja, hEe]
    rw [hlast]
    calc (D : Op nB) * xMat (∑ j : Fin k, (L (Fin.castSucc j) ⬝ᵥ x) • xbar (Fin.castSucc j)) * (D : Op nB)ᴴ *
          ((D : Op nB) * xMat ((L (Fin.last k) ⬝ᵥ x) • xbar (Fin.last k)) * (D : Op nB)ᴴ)
        = (D : Op nB) * xMat (∑ j : Fin k, (L (Fin.castSucc j) ⬝ᵥ x) • xbar (Fin.castSucc j)) *
          ((D : Op nB)ᴴ * (D : Op nB)) * xMat ((L (Fin.last k) ⬝ᵥ x) • xbar (Fin.last k)) * (D : Op nB)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDD', Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Split

end L8

theorem solution (nA nB k : ℕ) (L : Fin k → Bits nA) (xbar : Fin k → Bits nB) (D : UG nB)
    (hR : ∀ l : Fin k → ZMod 2, ∃ E ∈ xdLevel nB 2,
      (E : Op nB) = (D : Op nB) * xMat (∑ j, l j • xbar j) * (D : Op nB)ᴴ) :
    ∃ U ∈ adGroup (nA + nB) 3, (U : Op (nA + nB)) =
      feedforwardOp ReadoutBasis.Z L
        (fun l => (D : Op nB) * xMat (∑ j, l j • xbar j) * (D : Op nB)ᴴ) := by
  obtain ⟨U, hU, hUe⟩ := L8.main_ind (nA := nA) D k L xbar hR
  exact ⟨U, hU, by rw [hUe, L8.ff_eq_BD]⟩
