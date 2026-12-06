-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P85.residue_divisibility
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:11:58.150133+00:00
-- url     : https://prove2.me/submissions/4a8bba8a-677b-47fc-bbd4-fa0f3912aa8e

import Theorems.hex_93.hex_60.Thm_QAlgorithms_Papers_Independent_Intakethird100_P85_residue_ringHom
import Definitions.hex_d2.hex_ff.Def_QAlgorithms_Papers_Independent_Intakethird100_P85
noncomputable section

namespace RingLiftProof

open QAlgorithms.Papers.Independent.Gap48.P10

open scoped Classical BigOperators

local notation "ω" => QAlgorithms.gateT true true

lemma s2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma s2mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma lin_sqrt (x y : ℤ) (h : (x : ℝ) + (y : ℝ) * Real.sqrt 2 = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    have : Real.sqrt 2 = ((-x / y : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    exact irrational_sqrt_two ⟨_, this.symm⟩

lemma omega_eq : Complex.exp (Complex.I * Real.pi / 4) =
    ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  have : Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  apply Complex.ext <;> simp

lemma om_eq : QAlgorithms.gateT true true = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  simp [QAlgorithms.gateT, omega_eq]

lemma ocv_re (a : Fin 4 → ℤ) :
    (omegaCoordinatesValue a).re = a 3 + (a 2 - a 0) * (Real.sqrt 2 / 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := s2sq
  simp [omegaCoordinatesValue, om_eq, pow_succ, Complex.mul_re, Complex.mul_im]
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  ring_nf; rw [h3]; try rw [h2]
  ring

lemma ocv_im (a : Fin 4 → ℤ) :
    (omegaCoordinatesValue a).im = a 1 + (a 0 + a 2) * (Real.sqrt 2 / 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := s2sq
  simp [omegaCoordinatesValue, om_eq, pow_succ, Complex.mul_re, Complex.mul_im]
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, h2]
  ring_nf; rw [h3]; try rw [h2]
  ring

lemma ocv_inj (a b : Fin 4 → ℤ) (h : omegaCoordinatesValue a = omegaCoordinatesValue b) : a = b := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [ocv_re, ocv_re] at hr
  rw [ocv_im, ocv_im] at hi
  obtain ⟨r1, r2⟩ := lin_sqrt (2 * (a 3 - b 3)) ((a 2 - a 0) - (b 2 - b 0)) (by push_cast; linarith)
  obtain ⟨i1, i2⟩ := lin_sqrt (2 * (a 1 - b 1)) ((a 0 + a 2) - (b 0 + b 2)) (by push_cast; linarith)
  funext j
  fin_cases j <;> simp <;> omega

lemma coords_eq (a : Fin 4 → ℤ) : omegaCoordinates (omegaCoordinatesValue a) = a := by
  have h : InZomega (omegaCoordinatesValue a) := ⟨a, rfl⟩
  unfold omegaCoordinates
  rw [dif_pos h]
  exact ocv_inj _ _ (Classical.choose_spec h)

lemma residue_eq (a : Fin 4 → ℤ) : residue (omegaCoordinatesValue a) = fun j => (a j : ZMod 2) := by
  funext j; simp [residue, coords_eq]

lemma om2 : (ω) ^ 2 = Complex.I := by
  rw [om_eq]; apply Complex.ext <;> simp [pow_two, s2mul] <;> ring_nf <;> rw [s2sq] <;> norm_num

lemma om4 : (ω) ^ 4 = -1 := by
  rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, om2, Complex.I_sq]

def mulc (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0,
    a 1 * b 3 + a 2 * b 2 + a 3 * b 1 - a 0 * b 0,
    a 2 * b 3 + a 3 * b 2 - a 0 * b 1 - a 1 * b 0,
    a 3 * b 3 - a 0 * b 2 - a 1 * b 1 - a 2 * b 0]

lemma ocv_add (a b : Fin 4 → ℤ) :
    omegaCoordinatesValue a + omegaCoordinatesValue b = omegaCoordinatesValue (a + b) := by
  simp [omegaCoordinatesValue]; ring

lemma ocv_mul (a b : Fin 4 → ℤ) :
    omegaCoordinatesValue a * omegaCoordinatesValue b = omegaCoordinatesValue (mulc a b) := by
  simp only [omegaCoordinatesValue, mulc]
  simp
  linear_combination ((a 0 : ℂ) * b 0 * (ω) ^ 2 + ((a 0 : ℂ) * b 1 + a 1 * b 0) * (ω) +
    ((a 0 : ℂ) * b 2 + a 1 * b 1 + a 2 * b 0)) * om4

lemma ocv_zero : omegaCoordinatesValue 0 = 0 := by simp [omegaCoordinatesValue]

lemma ocv_one : omegaCoordinatesValue ![0, 0, 0, 1] = 1 := by simp [omegaCoordinatesValue]

lemma res_add {x y : ℂ} (hx : InZomega x) (hy : InZomega y) :
    residue (x + y) = residue x + residue y := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rw [ocv_add, residue_eq, residue_eq, residue_eq]; funext j; simp

lemma res_mul {x y : ℂ} (hx : InZomega x) (hy : InZomega y) :
    residue (x * y) = residueMultiply (residue x) (residue y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  rw [ocv_mul, residue_eq, residue_eq, residue_eq]
  funext l
  fin_cases l <;> simp [residueMultiply, Fin.sum_univ_four, mulc, CharTwo.neg_eq, CharTwo.sub_eq_add] <;> ring

lemma res_zero : residue 0 = 0 := by
  rw [← ocv_zero, residue_eq]; funext j; simp

lemma res_one : residue 1 = bits 1 := by
  rw [← ocv_one, residue_eq]; funext j; fin_cases j <;> rfl

lemma ocv_neg (a : Fin 4 → ℤ) :
    -omegaCoordinatesValue a = omegaCoordinatesValue (-a) := by
  simp [omegaCoordinatesValue]; ring

lemma Zw_add {x y : ℂ} (hx : InZomega x) (hy : InZomega y) : InZomega (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, (ocv_add a b).symm⟩

lemma Zw_neg {x : ℂ} (hx : InZomega x) : InZomega (-x) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨-a, (ocv_neg a).symm⟩

lemma Zw_mul {x y : ℂ} (hx : InZomega x) (hy : InZomega y) : InZomega (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨mulc a b, (ocv_mul a b).symm⟩

lemma ocv_s2 : omegaCoordinatesValue ![-1, 0, 1, 0] = ((Real.sqrt 2 : ℝ) : ℂ) := by
  simp [omegaCoordinatesValue]
  rw [pow_succ, om2, om_eq]; apply Complex.ext <;> simp <;> ring

lemma Zw_s2 : InZomega ((Real.sqrt 2 : ℝ) : ℂ) := ⟨_, ocv_s2⟩

lemma res_s2 : residue ((Real.sqrt 2 : ℝ) : ℂ) = bits 10 := by
  rw [← ocv_s2, residue_eq]; funext j; fin_cases j <;> decide

lemma twice_eq (a : Fin 4 → ℤ) : omegaCoordinatesValue (a + a) = 2 * omegaCoordinatesValue a := by rw [← ocv_add]; ring
lemma half_iff {t : ℂ} (ht : InZomega t) : InZomega (t / 2) ↔ residue t = 0 := by
  constructor
  · rintro ⟨b,hb⟩
    have he : t = omegaCoordinatesValue (b + b) := by rw [twice_eq,hb]; ring
    rw [he,residue_eq]
    funext j
    simp [CharTwo.add_self_eq_zero]
  · obtain ⟨a,rfl⟩ := ht
    rw [residue_eq]
    intro ha
    have hd (j : Fin 4) : (2 : ℤ) ∣ a j := (ZMod.intCast_zmod_eq_zero_iff_dvd (a j) 2).mp (congrFun ha j)
    choose b hb using hd
    have hab : a = b+b := by funext j; simpa [two_mul] using hb j
    refine ⟨b, ?_⟩
    rw [hab,twice_eq]; ring

end RingLiftProof

end

open RingLiftProof
noncomputable section

namespace QAlgorithms.Papers.Independent.Intakethird100.P85

open scoped Classical BigOperators

open QAlgorithms

open QAlgorithms.Papers.Independent.Gap48.P10
  (InZomega InDomega Residue bits residue residueMultiply Reducible)

open QAlgorithms.Papers.Independent.Support21.P13
  (synthesisRing integralRing coordinateValue HTLetter htWordMatrix EntriesInRing cliffordTLibrary)

local notation "omega" => QAlgorithms.gateT true true

local notation "sqrtTwo" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- Lemma 3, PDF p.3: quotients must belong to Z[omega]. -/
theorem _root_.solution (t : ℂ) (integral : InZomega t) :
    (InZomega (t / 2) ↔ TwiceReducible (residue t)) ∧
    (InZomega (t / sqrtTwo) ↔ Reducible (residue t)) := by
  have b0 : bits 0 = 0 := by funext i; fin_cases i <;> rfl
  have mult0 (y : Residue) : residueMultiply (bits 0) y = 0 := by
    rw [b0]; funext j; simp [residueMultiply]
  constructor
  · rw [half_iff integral]
    exact ⟨fun h => ⟨0,(mult0 _).trans h.symm⟩,fun ⟨y,hy⟩ => hy.symm.trans (mult0 y)⟩
  · have sq : sqrtTwo ^ 2 = 2 := by norm_cast; exact s2sq
    have hn : sqrtTwo ≠ 0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)))
    constructor
    · intro h
      refine ⟨residue (t / sqrtTwo), ?_⟩
      rw [← res_s2, ← res_mul Zw_s2 h]
      congr 1; field_simp
    · rintro ⟨y,hy⟩
      obtain ⟨v,hv,hr⟩ := residue_ringHom.2.2.2.2 y
      let w := sqrtTwo * v
      have hw : InZomega w := Zw_mul Zw_s2 hv
      have he : residue w = residue t := by rw [show w = sqrtTwo * v from rfl,res_mul Zw_s2 hv,res_s2,hr,hy]
      have hd : InZomega (t + -w) := Zw_add integral (Zw_neg hw)
      have hz : residue (t + -w) = 0 := by
        rw [res_add integral (Zw_neg hw),← he,← res_add hw (Zw_neg hw),add_neg_cancel,res_zero]
      have half := (half_iff hd).mpr hz
      have h := Zw_add hv (Zw_mul Zw_s2 half)
      convert h using 1
      dsimp [w]
      field_simp [hn]
      linear_combination (v*sqrtTwo-t)*sq

end QAlgorithms.Papers.Independent.Intakethird100.P85

end
