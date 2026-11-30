-- Prove2me | solution 1 for ConstGapCircuits.CG.clifford_closure_edges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:11:49.448476+00:00
-- url     : https://prove2.me/submissions/36e95c03-6b5f-4fe9-845c-a67c9d6011b1

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb

open scoped ComplexOrder
noncomputable section
namespace ConstGapCircuits.CGENLib
open ConstGapCircuits ConstGapCircuits.CG Matrix

def tens {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Mat n :=
  fun x y => ∏ i, M i (x i) (y i)

theorem pauli_eq_tens {n : ℕ} (p : Fin n → Fin 4) : pauli p = tens (fun i => pauliSingle (p i)) := rfl

theorem tens_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M * tens N = tens (fun i => M i * N i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.prod_mul_distrib]

theorem tens_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens (fun i => c i • M i) = (∏ i, c i) • tens M := by
  ext x z
  simp only [tens, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

theorem tens_one {n : ℕ} : tens (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : x = y
  · subst h; simp
  · have : ¬ ∀ i, x i = y i := fun h' => h (funext h')
    simp [h, this]

def letterPhase : Fin 4 → Fin 4 → ℕ := ![![0, 0, 0, 0], ![0, 0, 1, 3], ![0, 3, 0, 1], ![0, 1, 3, 0]]

theorem letter_mul (a b : Fin 4) :
    pauliSingle a * pauliSingle b = Complex.I ^ (letterPhase a b) • pauliSingle (letterMul a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, letterMul, letterPhase, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

theorem letter_swap (a b : Fin 4) :
    pauliSingle a * pauliSingle b =
      (if letterAnti a b = true then (-1 : ℂ) else 1) • (pauliSingle b * pauliSingle a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, letterAnti, Matrix.mul_apply, Fin.sum_univ_two]

theorem letter_herm (a : Fin 4) : (pauliSingle a)ᴴ = pauliSingle a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliSingle, Matrix.conjTranspose_apply]

theorem pauli_zero {n : ℕ} : pauli (0 : Fin n → Fin 4) = 1 := by
  rw [pauli_eq_tens]
  have : (fun i : Fin n => pauliSingle ((0 : Fin n → Fin 4) i)) = fun _ => 1 := by
    funext i; simp [pauliSingle]
  rw [this, tens_one]

theorem pauli_mul {n : ℕ} (p q : Fin n → Fin 4) :
    pauli p * pauli q = (∏ i, Complex.I ^ (letterPhase (p i) (q i))) • pauli (pmul p q) := by
  rw [pauli_eq_tens, pauli_eq_tens, tens_mul, pauli_eq_tens, ← tens_smul]
  congr 1
  funext i
  exact letter_mul _ _

theorem pauli_mul_phase {n : ℕ} (p q : Fin n → Fin 4) :
    ∃ k : ℕ, pauli p * pauli q = (Complex.I ^ k) • pauli (pmul p q) := by
  refine ⟨∑ i, letterPhase (p i) (q i), ?_⟩
  rw [pauli_mul, Finset.prod_pow_eq_pow_sum]

theorem pauli_swap {n : ℕ} (p q : Fin n → Fin 4) :
    pauli p * pauli q = ((-1 : ℂ) ^ (Finset.univ.filter fun i => letterAnti (p i) (q i) = true).card) •
      (pauli q * pauli p) := by
  rw [pauli_eq_tens, pauli_eq_tens, tens_mul, tens_mul]
  have : (fun i => pauliSingle (p i) * pauliSingle (q i)) = fun i =>
      (if letterAnti (p i) (q i) = true then (-1 : ℂ) else 1) • (pauliSingle (q i) * pauliSingle (p i)) := by
    funext i; exact letter_swap _ _
  rw [this, tens_smul, Finset.prod_ite]
  simp

theorem pauli_anti {n : ℕ} (p q : Fin n → Fin 4) (h : anti p q) :
    pauli p * pauli q = -(pauli q * pauli p) := by
  rw [pauli_swap, Odd.neg_one_pow h]; simp

theorem pauli_comm {n : ℕ} (p q : Fin n → Fin 4) (h : ¬ anti p q) :
    pauli p * pauli q = pauli q * pauli p := by
  rw [pauli_swap]
  unfold anti at h
  rw [Nat.not_odd_iff_even] at h
  rw [Even.neg_one_pow h]; simp

theorem pmul_self {n : ℕ} (p : Fin n → Fin 4) : pmul p p = 0 := by
  funext i; simp only [pmul]; generalize p i = a; fin_cases a <;> rfl

theorem pauli_sq {n : ℕ} (p : Fin n → Fin 4) : pauli p * pauli p = 1 := by
  rw [pauli_mul, pmul_self, pauli_zero]
  have : ∀ i, letterPhase (p i) (p i) = 0 := by
    intro i; generalize p i = a; fin_cases a <;> rfl
  simp [this]

theorem pauli_herm {n : ℕ} (p : Fin n → Fin 4) : (pauli p).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauli]
  rw [star_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h := congrFun (congrFun (letter_herm (p i)) (x i)) (y i)
  simpa [Matrix.conjTranspose_apply] using h

theorem star_pauli {n : ℕ} (p : Fin n → Fin 4) : star (pauli p) = pauli p := (pauli_herm p).eq

def la (a b : Fin 4) : ZMod 2 := if letterAnti a b = true then 1 else 0

def om {n : ℕ} (p q : Fin n → Fin 4) : ZMod 2 := ∑ i, la (p i) (q i)

theorem anti_iff_om {n : ℕ} (p q : Fin n → Fin 4) : anti p q ↔ om p q = 1 := by
  unfold anti om la
  rw [← ZMod.natCast_eq_one_iff_odd, Finset.natCast_card_filter]

theorem la_mul_left (a b c : Fin 4) : la (letterMul a b) c = la a c + la b c := by
  revert a b c; decide

theorem la_comm (a b : Fin 4) : la a b = la b a := by revert a b; decide

theorem la_self (a : Fin 4) : la a a = 0 := by revert a; decide

theorem la_zero_left (a : Fin 4) : la 0 a = 0 := by revert a; decide

theorem la_zero_right (a : Fin 4) : la a 0 = 0 := by revert a; decide

theorem om_pmul_left {n : ℕ} (a b q : Fin n → Fin 4) : om (pmul a b) q = om a q + om b q := by
  unfold om pmul; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => la_mul_left _ _ _)

theorem om_comm {n : ℕ} (p q : Fin n → Fin 4) : om p q = om q p := by
  unfold om; exact Finset.sum_congr rfl (fun i _ => la_comm _ _)

theorem om_pmul_right {n : ℕ} (a b q : Fin n → Fin 4) : om q (pmul a b) = om q a + om q b := by
  rw [om_comm, om_pmul_left, om_comm a, om_comm b]

theorem om_self {n : ℕ} (p : Fin n → Fin 4) : om p p = 0 := by
  unfold om; simp [la_self]

theorem om_zero_left {n : ℕ} (p : Fin n → Fin 4) : om 0 p = 0 := by
  unfold om; simp [la_zero_left]

theorem om_single_right {n : ℕ} (p : Fin n → Fin 4) (i : Fin n) (a : Fin 4) :
    om p (Pi.single i a) = la (p i) a := by
  unfold om
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb, la_zero_right]
  · simp

theorem om_single_left {n : ℕ} (p : Fin n → Fin 4) (i : Fin n) (a : Fin 4) :
    om (Pi.single i a) p = la a (p i) := by
  rw [om_comm, om_single_right, la_comm]

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem pauli_swap' {n : ℕ} (p q : Fin n → Fin 4) :
    pauli p * pauli q = (if om p q = 1 then (-1 : ℂ) else 1) • (pauli q * pauli p) := by
  by_cases h : om p q = 1
  · rw [if_pos h, pauli_anti p q ((anti_iff_om p q).mpr h)]; simp
  · rw [if_neg h, pauli_comm p q (fun h' => h ((anti_iff_om p q).mp h'))]; simp

theorem pmul_assoc {n : ℕ} (a b c : Fin n → Fin 4) : pmul (pmul a b) c = pmul a (pmul b c) := by
  funext i; simp only [pmul]; generalize a i = x; generalize b i = y; generalize c i = z
  revert x y z; decide

theorem pmul_comm {n : ℕ} (a b : Fin n → Fin 4) : pmul a b = pmul b a := by
  funext i; simp only [pmul]; generalize a i = x; generalize b i = y; revert x y; decide

theorem pmul_zero_left {n : ℕ} (a : Fin n → Fin 4) : pmul 0 a = a := by
  funext i; simp only [pmul, Pi.zero_apply]; generalize a i = x; revert x; decide

theorem pmul_cancel {n : ℕ} (a b : Fin n → Fin 4) : pmul a (pmul a b) = b := by
  rw [← pmul_assoc, pmul_self, pmul_zero_left]

theorem pmul_eq_zero {n : ℕ} (a b : Fin n → Fin 4) (h : pmul a b = 0) : a = b := by
  funext i
  have := congrFun h i
  simp only [pmul, Pi.zero_apply] at this
  revert this; generalize a i = x; generalize b i = y; revert x y; decide

theorem lin_mul {n : ℕ} (P : Mat n) (hP : P * P = 1) (a b c d : ℂ) :
    (a • (1 : Mat n) + b • P) * (c • (1 : Mat n) + d • P) = (a * c + b * d) • (1 : Mat n) + (a * d + b * c) • P := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hP]
  module

theorem rotation_mul {n : ℕ} (p : Fin n → Fin 4) (θ φ : ℝ) :
    rotation p θ * rotation p φ = rotation p (θ + φ) := by
  unfold rotation
  rw [lin_mul _ (pauli_sq p), Real.cos_add, Real.sin_add]
  congr 2
  · push_cast; ring_nf; rw [Complex.I_sq]; ring
  · push_cast; ring

theorem rotation_zero {n : ℕ} (p : Fin n → Fin 4) : rotation p 0 = 1 := by
  simp [rotation]

theorem rotation_pi_div_two {n : ℕ} (p : Fin n → Fin 4) :
    rotation p (Real.pi / 2) = Complex.I • pauli p := by
  simp [rotation]

theorem star_rotation {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ) :
    star (rotation p θ) = rotation p (-θ) := by
  unfold rotation
  rw [star_add, star_smul, star_smul, star_one, star_pauli, Real.cos_neg, Real.sin_neg]
  congr 1
  · rw [Complex.star_def, Complex.conj_ofReal]
  · congr 1; rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring

theorem rotation_unitary {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ) :
    rotation p θ ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_rotation, rotation_mul, add_neg_cancel, rotation_zero]

theorem exists_anti_letter (c : Fin 4) (hc : c ≠ 0) : ∃ d : Fin 4, la d c = 1 := by
  revert c; decide

theorem exists_anti {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) : ∃ q : Fin n → Fin 4, om q p = 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
  obtain ⟨d, hd⟩ := exists_anti_letter (p j) hj
  exact ⟨Pi.single j d, by rw [om_single_left]; exact hd⟩

theorem conj_neg_rotation {n : ℕ} (p q : Fin n → Fin 4) (h : om q p = 1) (θ : ℝ) :
    pauli q * rotation p θ * pauli q = rotation p (-θ) := by
  have hqp : pauli q * pauli p = -(pauli p * pauli q) := pauli_anti q p ((anti_iff_om q p).mpr h)
  unfold rotation
  rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, pauli_sq, mul_smul_comm, smul_mul_assoc,
    hqp, neg_mul, mul_assoc, pauli_sq, mul_one, Real.cos_neg, Real.sin_neg]
  push_cast
  rw [smul_neg, ← neg_smul]
  congr 2; ring

theorem det_rotation_sq {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    (rotation p θ).det * (rotation p θ).det = 1 := by
  obtain ⟨q, hq⟩ := exists_anti p hp
  have h1 : (rotation p θ).det = (rotation p (-θ)).det := by
    rw [← conj_neg_rotation p q hq θ, det_mul, det_mul]
    have : (pauli q).det * (pauli q).det = 1 := by rw [← det_mul, pauli_sq, det_one]
    linear_combination (-(rotation p θ).det) * this
  nth_rewrite 2 [h1]
  rw [← det_mul, rotation_mul, add_neg_cancel, rotation_zero, det_one]

theorem det_rotation {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    (rotation p θ).det = 1 := by
  have hval : ∀ φ : ℝ, (rotation p φ).det = 1 ∨ (rotation p φ).det = -1 :=
    fun φ => mul_self_eq_one_iff.mp (det_rotation_sq p hp φ)
  rcases hval θ with h | h
  · exact h
  · exfalso
    let f : ℝ → ℝ := fun φ => ((rotation p φ).det).re
    have hf : Continuous f := by
      have : Continuous fun φ : ℝ => rotation p φ := by
        unfold rotation; fun_prop
      exact Complex.continuous_re.comp this.matrix_det
    have hθ : f θ = -1 := by simp [f, h]
    have h0 : f 0 = 1 := by simp [f, rotation_zero]
    obtain ⟨c, hc⟩ := intermediate_value_univ θ 0 hf (show (0:ℝ) ∈ Set.Icc (f θ) (f 0) by
      rw [hθ, h0]; constructor <;> norm_num)
    rcases hval c with h' | h' <;> simp [f, h'] at hc

theorem rotation_mem_SU {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    rotation p θ ∈ SU n :=
  Matrix.mem_specialUnitaryGroup_iff.mpr ⟨rotation_unitary p θ, det_rotation p hp θ⟩

def rotSU {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) : SU n := ⟨rotation p θ, rotation_mem_SU p hp θ⟩

theorem coe_inv_SU {n : ℕ} (g : SU n) : ((g⁻¹ : SU n) : Mat n) = star (g : Mat n) := rfl

theorem SU_mul_star {n : ℕ} (g : SU n) : (g : Mat n) * star (g : Mat n) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1

theorem SU_star_mul {n : ℕ} (g : SU n) : star (g : Mat n) * (g : Mat n) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1

theorem conj_comm {n : ℕ} (w p : Fin n → Fin 4) (h : om w p ≠ 1) (θ : ℝ) :
    rotation w θ * pauli p * rotation w (-θ) = pauli p := by
  have hc : pauli w * pauli p = pauli p * pauli w := pauli_comm w p (fun h' => h ((anti_iff_om w p).mp h'))
  have : rotation w θ * pauli p = pauli p * rotation w θ := by
    unfold rotation; rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, hc]
  rw [this, mul_assoc, rotation_mul, add_neg_cancel, rotation_zero, mul_one]

theorem conj_anti_gen {n : ℕ} (W P : Mat n) (hW : W * W = 1) (hPW : P * W = -(W * P)) (a b : ℂ) :
    (a • (1 : Mat n) + b • W) * P * (a • (1 : Mat n) + (-b) • W) = (a * a + b * b) • P + (2 * a * b) • (W * P) := by
  have e2 : W * (W * P) = P := by rw [← mul_assoc, hW, one_mul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, hPW, mul_neg,
    smul_neg, e2]
  module

theorem conj_anti {n : ℕ} (w p : Fin n → Fin 4) (h : om w p = 1) (θ : ℝ) :
    rotation w θ * pauli p * rotation w (-θ) =
      (Real.cos (2 * θ) : ℂ) • pauli p + (Complex.I * Real.sin (2 * θ)) • (pauli w * pauli p) := by
  have ha : pauli p * pauli w = -(pauli w * pauli p) := by
    rw [om_comm] at h; exact pauli_anti p w ((anti_iff_om p w).mpr h)
  unfold rotation
  rw [Real.cos_neg, Real.sin_neg]
  have e : (Complex.I * ((-Real.sin θ : ℝ) : ℂ)) = -(Complex.I * (Real.sin θ : ℂ)) := by push_cast; ring
  rw [e, conj_anti_gen _ _ (pauli_sq w) ha]
  have hc2 : Real.cos (2 * θ) = Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq θ]
  congr 2
  · rw [hc2]; push_cast; linear_combination (Complex.sin θ * Complex.sin θ) * Complex.I_mul_I
  · rw [Real.sin_two_mul]; push_cast; ring

theorem conj_phase {n : ℕ} (w p : Fin n → Fin 4) (θ : ℝ) (hθ : θ = Real.pi / 4 ∨ θ = -(Real.pi / 4)) :
    ∃ (m : ℕ) (q : Fin n → Fin 4), rotation w θ * pauli p * rotation w (-θ) = Complex.I ^ m • pauli q ∧
      (om w p ≠ 1 → q = p) ∧ (om w p = 1 → q = pmul w p) := by
  by_cases h : om w p = 1
  · obtain ⟨k, hk⟩ := pauli_mul_phase w p
    rw [conj_anti w p h, hk]
    rcases hθ with hθ | hθ
    · refine ⟨k + 1, pmul w p, ?_, fun h' => absurd h h', fun _ => rfl⟩
      have h1 : 2 * θ = Real.pi / 2 := by rw [hθ]; ring
      rw [h1, Real.cos_pi_div_two, Real.sin_pi_div_two, smul_smul, pow_succ]
      simp [mul_comm]
    · refine ⟨k + 3, pmul w p, ?_, fun h' => absurd h h', fun _ => rfl⟩
      have h1 : 2 * θ = -(Real.pi / 2) := by rw [hθ]; ring
      rw [h1, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, smul_smul, pow_add]
      have : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      rw [this]; simp [mul_comm]
  · exact ⟨0, p, by rw [conj_comm w p h, pow_zero, one_smul], fun _ => rfl, fun h' => absurd h' h⟩

theorem specialPauli_conj {n : ℕ} (g : SU n)
    (hg : ∀ (m : ℕ) (p : Fin n → Fin 4), ∃ (m' : ℕ) (q : Fin n → Fin 4),
      (g : Mat n) * (Complex.I ^ m • pauli p) * star (g : Mat n) = Complex.I ^ m' • pauli q) :
    ∀ h ∈ specialPauliSet n, g * h * g⁻¹ ∈ specialPauliSet n := by
  rintro h ⟨k, p, hk⟩
  obtain ⟨m', q, hm⟩ := hg k p
  refine ⟨⟨m' % 4, Nat.mod_lt _ (by norm_num)⟩, q, ?_⟩
  change (g : Mat n) * (h : Mat n) * ((g⁻¹ : SU n) : Mat n) = _
  rw [coe_inv_SU, hk, hm]
  simp only
  rw [← Complex.I_pow_eq_pow_mod]

theorem rot_conj_phase {n : ℕ} (w : Fin n → Fin 4) (θ : ℝ) (hθ : θ = Real.pi / 4 ∨ θ = -(Real.pi / 4))
    (m : ℕ) (p : Fin n → Fin 4) : ∃ (m' : ℕ) (q : Fin n → Fin 4),
      rotation w θ * (Complex.I ^ m • pauli p) * star (rotation w θ) = Complex.I ^ m' • pauli q := by
  obtain ⟨m1, q, hq, -, -⟩ := conj_phase w p θ hθ
  refine ⟨m + m1, q, ?_⟩
  rw [star_rotation, mul_smul_comm, smul_mul_assoc, hq, smul_smul, pow_add]

theorem mem_clifford_iff {n : ℕ} (U : SU n) :
    U ∈ clifford n ↔ U ∈ Subgroup.normalizer (specialPauliSet n) := Iff.rfl

theorem rotSU_val {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    ((rotSU p hp θ : SU n) : Mat n) = rotation p θ := rfl

theorem rot_mem_clifford {n : ℕ} (w : Fin n → Fin 4) (hw : w ≠ 0) :
    rotSU w hw (Real.pi / 4) ∈ clifford n := by
  rw [mem_clifford_iff, Subgroup.mem_set_normalizer_iff]
  have k1 : ∀ (m : ℕ) (p : Fin n → Fin 4), ∃ (m' : ℕ) (q : Fin n → Fin 4),
      ((rotSU w hw (Real.pi / 4) : SU n) : Mat n) * (Complex.I ^ m • pauli p) *
        star ((rotSU w hw (Real.pi / 4) : SU n) : Mat n) = Complex.I ^ m' • pauli q := by
    intro m p; rw [rotSU_val]; exact rot_conj_phase w (Real.pi / 4) (Or.inl rfl) m p
  have k2 : ∀ (m : ℕ) (p : Fin n → Fin 4), ∃ (m' : ℕ) (q : Fin n → Fin 4),
      ((rotSU w hw (-(Real.pi / 4)) : SU n) : Mat n) * (Complex.I ^ m • pauli p) *
        star ((rotSU w hw (-(Real.pi / 4)) : SU n) : Mat n) = Complex.I ^ m' • pauli q := by
    intro m p; rw [rotSU_val]; exact rot_conj_phase w (-(Real.pi / 4)) (Or.inr rfl) m p
  have hinv : ((rotSU w hw (Real.pi / 4))⁻¹ : SU n) = rotSU w hw (-(Real.pi / 4)) := by
    apply Subtype.ext; rw [coe_inv_SU, rotSU_val, rotSU_val]; exact star_rotation w _
  intro h
  constructor
  · exact specialPauli_conj _ k1 h
  · intro hh
    have := specialPauli_conj _ k2 _ hh
    rw [← hinv, inv_inv] at this
    have e : (rotSU w hw (Real.pi / 4))⁻¹ * (rotSU w hw (Real.pi / 4) * h * (rotSU w hw (Real.pi / 4))⁻¹) *
        rotSU w hw (Real.pi / 4) = h := by group
    rwa [e] at this

def rotCl {n : ℕ} (w : Fin n → Fin 4) (hw : w ≠ 0) : Cl n := ⟨rotSU w hw (Real.pi / 4), rot_mem_clifford w hw⟩

theorem rotCl_val {n : ℕ} (w : Fin n → Fin 4) (hw : w ≠ 0) :
    (((rotCl w hw : Cl n) : SU n) : Mat n) = rotation w (Real.pi / 4) := rfl

def Img {n : ℕ} (A : Mat n) (p q : Fin n → Fin 4) : Prop :=
  ∃ s : ℂ, A * pauli p * star A = s • pauli q

theorem img_comp {n : ℕ} {A B : Mat n} {p q r : Fin n → Fin 4} (h1 : Img A p q) (h2 : Img B q r) :
    Img (B * A) p r := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  refine ⟨s * t, ?_⟩
  rw [star_mul, show B * A * pauli p * (star A * star B) = B * (A * pauli p * star A) * star B by
    simp only [mul_assoc], hs, mul_smul_comm, smul_mul_assoc, ht, smul_smul]

theorem img_one {n : ℕ} (p : Fin n → Fin 4) : Img (1 : Mat n) p p := ⟨1, by simp⟩

theorem cliff_img {n : ℕ} (g : SU n) (hg : g ∈ clifford n) (p : Fin n → Fin 4) :
    ∃ q, Img (g : Mat n) p q := by
  by_cases hp : p = 0
  · subst hp
    exact ⟨0, 1, by rw [pauli_zero, mul_one, SU_mul_star, one_smul]⟩
  · have hmem : rotSU p hp (Real.pi / 2) ∈ specialPauliSet n :=
      ⟨1, p, by simp [rotSU, rotation_pi_div_two]⟩
    have hn : g ∈ Subgroup.normalizer (specialPauliSet n) := (mem_clifford_iff g).mp hg
    obtain ⟨k, q, hk⟩ := (Subgroup.mem_set_normalizer_iff.mp hn _).mp hmem
    refine ⟨q, -Complex.I * Complex.I ^ (k : ℕ), ?_⟩
    have e : ((g * rotSU p hp (Real.pi / 2) * g⁻¹ : SU n) : Mat n) =
        Complex.I • ((g : Mat n) * pauli p * star (g : Mat n)) := by
      change (g : Mat n) * rotation p (Real.pi / 2) * ((g⁻¹ : SU n) : Mat n) = _
      rw [coe_inv_SU, rotation_pi_div_two, mul_smul_comm, smul_mul_assoc]
    rw [e] at hk
    have := congrArg (fun M => (-Complex.I) • M) hk
    simp only [smul_smul] at this
    rw [← this, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

theorem mat_one_ne_zero {n : ℕ} : (1 : Mat n) ≠ 0 := one_ne_zero

theorem eq_of_smul_eq {n : ℕ} {M : Mat n} (hM : M ≠ 0) {c d : ℂ} (h : c • M = d • M) : c = d := by
  by_contra hcd
  apply hM
  ext x y
  have := congrFun (congrFun h x) y
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  have h2 : (c - d) * M x y = 0 := by rw [sub_mul, this, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) hcd
  · simpa using h3

theorem img_sq {n : ℕ} (g : SU n) {p q : Fin n → Fin 4} {s : ℂ}
    (hs : (g : Mat n) * pauli p * star (g : Mat n) = s • pauli q) : s * s = 1 := by
  have h1 : ((g : Mat n) * pauli p * star (g : Mat n)) * ((g : Mat n) * pauli p * star (g : Mat n)) = 1 := by
    have : ((g : Mat n) * pauli p * star (g : Mat n)) * ((g : Mat n) * pauli p * star (g : Mat n)) =
      (g : Mat n) * pauli p * (star (g : Mat n) * (g : Mat n)) * pauli p * star (g : Mat n) := by
      simp only [mul_assoc]
    rw [this, SU_star_mul, mul_one, mul_assoc (g : Mat n), pauli_sq, mul_one, SU_mul_star]
  rw [hs, smul_mul_smul_comm, pauli_sq] at h1
  exact eq_of_smul_eq mat_one_ne_zero (by rw [h1, one_smul])

theorem img_s_ne {n : ℕ} (g : SU n) {p q : Fin n → Fin 4} {s : ℂ}
    (hs : (g : Mat n) * pauli p * star (g : Mat n) = s • pauli q) : s ≠ 0 := by
  intro h0; have := img_sq g hs; rw [h0, zero_mul] at this; exact zero_ne_one this

theorem om_invariant {n : ℕ} (g : SU n) {p p' q q' : Fin n → Fin 4}
    (hp : Img (g : Mat n) p p') (hq : Img (g : Mat n) q q') : om p' q' = om p q := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  set G : Mat n := (g : Mat n)
  have key : ∀ M N : Mat n, G * (M * N) * star G = (G * M * star G) * (G * N * star G) := by
    intro M N
    have : (G * M * star G) * (G * N * star G) = G * M * (star G * G) * N * star G := by simp only [mul_assoc]
    rw [this, SU_star_mul, mul_one]; simp only [mul_assoc]
  have e1 := key (pauli p) (pauli q)
  rw [pauli_swap' p q, mul_smul_comm, smul_mul_assoc, key, hs, ht] at e1
  simp only [smul_mul_smul_comm] at e1
  rw [pauli_swap' p' q'] at e1
  simp only [smul_smul] at e1
  have hM : pauli q' * pauli p' ≠ 0 := by
    intro h0
    have : (pauli p' * pauli q') * (pauli q' * pauli p') = 1 := by
      rw [mul_assoc, ← mul_assoc (pauli q'), pauli_sq, one_mul, pauli_sq]
    rw [h0, mul_zero] at this; exact mat_one_ne_zero this.symm
  have e2 := eq_of_smul_eq hM e1
  have hst : s * t ≠ 0 := mul_ne_zero (img_s_ne g hs) (img_s_ne g ht)
  have e3 : (if om p' q' = 1 then (-1 : ℂ) else 1) = (if om p q = 1 then (-1 : ℂ) else 1) := by
    have : s * t * (if om p' q' = 1 then (-1 : ℂ) else 1) = s * t * (if om p q = 1 then (-1 : ℂ) else 1) := by
      linear_combination -e2
    exact mul_left_cancel₀ hst this
  rcases zmod2_cases (om p q) with h1 | h1 <;> rcases zmod2_cases (om p' q') with h2 | h2 <;>
    simp [h1, h2] at e3 ⊢ <;> norm_num at e3

end ConstGapCircuits.CGENLib
end


open scoped ComplexOrder
noncomputable section
namespace ConstGapCircuits.CGENLib
open ConstGapCircuits ConstGapCircuits.CG Matrix

def T {n : ℕ} (w p : Fin n → Fin 4) : Fin n → Fin 4 := if om w p = 1 then pmul w p else p

def TStep {n : ℕ} (Ok : (Fin n → Fin 4) → Prop) (p q : Fin n → Fin 4) : Prop :=
  ∃ w, Ok w ∧ w ≠ 0 ∧ q = T w p

abbrev TReach {n : ℕ} (Ok : (Fin n → Fin 4) → Prop) := Relation.ReflTransGen (TStep Ok)

def SuppIn {n : ℕ} (S : Fin n → Prop) (p : Fin n → Fin 4) : Prop := ∀ i, ¬ S i → p i = 0

theorem zmod_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  rcases zmod2_cases x with h' | h'
  · exact h'
  · exact absurd h' h

theorem T_ne_zero {n : ℕ} (w p : Fin n → Fin 4) (hp : p ≠ 0) : T w p ≠ 0 := by
  unfold T; split_ifs with h
  · intro h0; have := pmul_eq_zero _ _ h0; subst this; rw [om_self] at h; exact zero_ne_one h
  · exact hp

theorem T_of_ne {n : ℕ} (w p : Fin n → Fin 4) (h : om w p ≠ 1) : T w p = p := by
  unfold T; rw [if_neg h]

theorem pmul_ne_zero_of_om {n : ℕ} (u v : Fin n → Fin 4) (h : om u v = 1) : pmul u v ≠ 0 := by
  intro h0; have := pmul_eq_zero _ _ h0; subst this; rw [om_self] at h; exact zero_ne_one h

theorem T_one_step {n : ℕ} (Ok : (Fin n → Fin 4) → Prop) (u v : Fin n → Fin 4) (huv : om u v = 1)
    (hOk : Ok (pmul u v)) : TReach Ok u v := by
  apply Relation.ReflTransGen.single
  refine ⟨pmul u v, hOk, pmul_ne_zero_of_om u v huv, ?_⟩
  unfold T
  rw [if_pos (by rw [om_pmul_left, om_self, zero_add, om_comm]; exact huv), pmul_comm, pmul_cancel]

theorem suppIn_single {n : ℕ} (S : Fin n → Prop) (a : Fin n) (ha : S a) (d : Fin 4) :
    SuppIn S (Pi.single a d) := by
  intro i hi
  have : i ≠ a := fun h => hi (h ▸ ha)
  simp [this]

theorem suppIn_pmul {n : ℕ} (S : Fin n → Prop) (u v : Fin n → Fin 4) (hu : SuppIn S u) (hv : SuppIn S v) :
    SuppIn S (pmul u v) := by
  intro i hi; simp only [pmul, hu i hi, hv i hi]; rfl

theorem lemmaA {n : ℕ} (S : Fin n → Prop) (Ok : (Fin n → Fin 4) → Prop) (hOk : ∀ w, SuppIn S w → Ok w)
    (u v : Fin n → Fin 4) (hu : u ≠ 0) (hv : v ≠ 0) (hSu : SuppIn S u) (hSv : SuppIn S v) :
    TReach Ok u v := by
  by_cases huv : om u v = 1
  · exact T_one_step Ok u v huv (hOk _ (suppIn_pmul S u v hSu hSv))
  suffices h : ∃ w, SuppIn S w ∧ om u w = 1 ∧ om w v = 1 by
    obtain ⟨w, hw, h1, h2⟩ := h
    exact (T_one_step Ok u w h1 (hOk _ (suppIn_pmul S u w hSu hw))).trans
      (T_one_step Ok w v h2 (hOk _ (suppIn_pmul S w v hw hSv)))
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hv
  have hSa : S a := by by_contra h; exact ha (hSu a h)
  have hSb : S b := by by_contra h; exact hb (hSv b h)
  obtain ⟨d1, hd1⟩ := exists_anti_letter (u a) ha
  obtain ⟨d2, hd2⟩ := exists_anti_letter (v b) hb
  have e1 : om u (Pi.single a d1) = 1 := by rw [om_single_right, la_comm]; exact hd1
  have e2 : om (Pi.single b d2) v = 1 := by rw [om_single_left]; exact hd2
  by_cases h1 : om (Pi.single a d1) v = 1
  · exact ⟨_, suppIn_single S a hSa d1, e1, h1⟩
  by_cases h2 : om u (Pi.single b d2) = 1
  · exact ⟨_, suppIn_single S b hSb d2, h2, e2⟩
  refine ⟨pmul (Pi.single a d1) (Pi.single b d2),
    suppIn_pmul S _ _ (suppIn_single S a hSa d1) (suppIn_single S b hSb d2), ?_, ?_⟩
  · rw [om_pmul_right, e1, zmod_ne_one h2, add_zero]
  · rw [om_pmul_left, e2, zmod_ne_one h1, zero_add]

theorem lift_TReach {n : ℕ} {Ok Ok' : (Fin n → Fin 4) → Prop} (h : ∀ w, Ok w → Ok' w) {u v : Fin n → Fin 4}
    (hr : TReach Ok u v) : TReach Ok' u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨w, hw, hw0, rfl⟩ := hs
    exact ih.tail ⟨w, h w hw, hw0, rfl⟩

def Xs {n : ℕ} (j : Fin n) : Fin n → Fin 4 := Pi.single j 1
def Zs {n : ℕ} (j : Fin n) : Fin n → Fin 4 := Pi.single j 3
def Ys {n : ℕ} (j : Fin n) : Fin n → Fin 4 := Pi.single j 2

theorem om_single_single {n : ℕ} (i j : Fin n) (a b : Fin 4) :
    om (Pi.single i a) (Pi.single j b) = if i = j then la a b else 0 := by
  rw [om_single_left]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne h, la_zero_right]

theorem pmul_single {n : ℕ} (j : Fin n) (a b : Fin 4) :
    pmul (Pi.single j a) (Pi.single j b) = Pi.single j (letterMul a b) := by
  funext i
  by_cases h : i = j
  · subst h; simp [pmul]
  · simp [pmul, Pi.single_eq_of_ne h]; rfl

theorem letter_zero_of_la (c : Fin 4) (h1 : la c 1 = 0) (h3 : la c 3 = 0) : c = 0 := by
  revert c; decide

theorem zero_of_om {n : ℕ} (u : Fin n → Fin 4) (i : Fin n) (h1 : om u (Xs i) = 0) (h3 : om u (Zs i) = 0) :
    u i = 0 := by
  rw [Xs, om_single_right] at h1; rw [Zs, om_single_right] at h3
  exact letter_zero_of_la _ h1 h3

theorem Xs_ne_zero {n : ℕ} (j : Fin n) : Xs j ≠ 0 := by
  intro h; have := congrFun h j; simp [Xs] at this

theorem Zs_ne_zero {n : ℕ} (j : Fin n) : Zs j ≠ 0 := by
  intro h; have := congrFun h j; simp [Zs] at this

theorem lemmaB {n : ℕ} (S : Fin n → Prop) (j : Fin n) (hj : S j) (v : Fin n → Fin 4)
    (hv : om (Xs j) v = 1) (hSv : SuppIn S v) :
    TReach (fun w => SuppIn S w ∧ om w (Xs j) = 0) v (Zs j) := by
  have hXZ : om (Xs j) (Zs j) = 1 := by rw [Xs, Zs, om_single_single, if_pos rfl]; rfl
  have hZX : om (Zs j) (Xs j) = 1 := by rw [om_comm]; exact hXZ
  have hY : Ys j = pmul (Xs j) (Zs j) := by rw [Xs, Zs, Ys, pmul_single]; rfl
  have hvX : om v (Xs j) = 1 := by rw [om_comm]; exact hv
  by_cases hvz : om v (Zs j) = 1
  · refine T_one_step _ v (Zs j) hvz ⟨suppIn_pmul S _ _ hSv (suppIn_single S j hj 3), ?_⟩
    rw [om_pmul_left, hvX, hZX]; rfl
  · have hvz0 := zmod_ne_one hvz
    have hvY : om v (Ys j) = 1 := by rw [hY, om_pmul_right, hvX, hvz0, add_zero]
    have s1 : TReach (fun w => SuppIn S w ∧ om w (Xs j) = 0) v (Ys j) := by
      refine T_one_step _ v (Ys j) hvY ⟨suppIn_pmul S _ _ hSv (suppIn_single S j hj 2), ?_⟩
      rw [om_pmul_left, hvX, Ys, Xs, om_single_single, if_pos rfl]; rfl
    have s2 : TReach (fun w => SuppIn S w ∧ om w (Xs j) = 0) (Ys j) (Zs j) := by
      refine T_one_step _ _ _ (by rw [Ys, Zs, om_single_single, if_pos rfl]; rfl) ?_
      rw [Ys, Zs, pmul_single]
      refine ⟨suppIn_single S j hj _, ?_⟩
      rw [Xs, om_single_single, if_pos rfl]; rfl
    exact s1.trans s2

def cm {n : ℕ} (a : Cl n) : Mat n := ((a : SU n) : Mat n)

theorem cm_mul {n : ℕ} (a b : Cl n) : cm (a * b) = cm a * cm b := rfl
theorem cm_one {n : ℕ} : cm (1 : Cl n) = 1 := rfl
theorem cm_inv {n : ℕ} (a : Cl n) : cm a⁻¹ = star (cm a) := rfl

theorem img_rot {n : ℕ} (w p : Fin n → Fin 4) : Img (rotation w (Real.pi / 4)) p (T w p) := by
  obtain ⟨m, q, hq, h1, h2⟩ := conj_phase w p (Real.pi / 4) (Or.inl rfl)
  refine ⟨Complex.I ^ m, ?_⟩
  rw [star_rotation, hq]
  unfold T
  split_ifs with h
  · rw [h2 h]
  · rw [h1 h]

theorem realize {n : ℕ} (H : Subgroup (Cl n)) (hH : ∀ w (hw : w ≠ 0), rotCl w hw ∈ H)
    (F : (Fin n → Fin 4) → Prop) (Ok : (Fin n → Fin 4) → Prop)
    (hOk : ∀ w, Ok w → w ≠ 0 → ∀ f, F f → om w f ≠ 1) {u v : Fin n → Fin 4} (hr : TReach Ok u v) :
    ∃ r ∈ H, (∀ f, F f → Img (cm r) f f) ∧ Img (cm r) u v := by
  induction hr with
  | refl => exact ⟨1, H.one_mem, fun f _ => img_one f, img_one _⟩
  | tail _ hs ih =>
    obtain ⟨r, hr, hF, hu⟩ := ih
    obtain ⟨w, hw, hw0, rfl⟩ := hs
    refine ⟨rotCl w hw0 * r, H.mul_mem (hH w hw0) hr, fun f hf => ?_, ?_⟩
    · have := img_rot w f
      rw [T_of_ne w f (hOk w hw hw0 f hf)] at this
      exact img_comp (hF f hf) this
    · exact img_comp hu (img_rot w _)

def flipq {n : ℕ} (i : Fin n) (x : Qubits n) : Qubits n := Function.update x i (x i + 1)

theorem flipq_flipq {n : ℕ} (i : Fin n) (x : Qubits n) : flipq i (flipq i x) = x := by
  funext k
  by_cases h : k = i
  · subst h; simp [flipq]; generalize x k = a; revert a; decide
  · simp [flipq, Function.update_of_ne h]

theorem pauli_single_apply {n : ℕ} (i : Fin n) (a : Fin 4) (x y : Qubits n) :
    pauli (Pi.single i a) x y = pauliSingle a (x i) (y i) * (if ∀ k, k ≠ i → x k = y k then 1 else 0) := by
  unfold pauli
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Pi.single_eq_same]
  congr 1
  have : ∀ k ∈ Finset.univ.erase i, pauliSingle ((Pi.single i a : Fin n → Fin 4) k) (x k) (y k) = if x k = y k then 1 else 0 := by
    intro k hk
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk)]
    simp [pauliSingle, Matrix.one_apply]
  rw [Finset.prod_congr rfl this, Finset.prod_boole]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]

theorem pauliZ_apply {n : ℕ} (i : Fin n) (x y : Qubits n) :
    pauli (Zs i) x y = if x = y then pauliSingle 3 (x i) (x i) else 0 := by
  rw [Zs, pauli_single_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    by_cases hi : x i = y i
    · have : ¬ ∀ k, k ≠ i → x k = y k := fun h' =>
        h (funext fun k => if hk : k = i then hk ▸ hi else h' k hk)
      simp [this]
    · have : pauliSingle 3 (x i) (y i) = 0 := by
        revert hi; generalize x i = a; generalize y i = b
        intro hi; fin_cases a <;> fin_cases b <;> simp_all [pauliSingle]
      simp [this]

theorem pauliX_apply {n : ℕ} (i : Fin n) (x y : Qubits n) :
    pauli (Xs i) x y = if y = flipq i x then 1 else 0 := by
  rw [Xs, pauli_single_apply]
  have hps : pauliSingle 1 (x i) (y i) = if y i = x i + 1 then 1 else 0 := by
    generalize x i = a; generalize y i = b
    fin_cases a <;> fin_cases b <;> simp [pauliSingle]
  rw [hps]
  have hiff : y = flipq i x ↔ (y i = x i + 1 ∧ ∀ k, k ≠ i → x k = y k) := by
    constructor
    · rintro rfl
      refine ⟨by simp [flipq], fun k hk => by simp [flipq, Function.update_of_ne hk]⟩
    · rintro ⟨h1, h2⟩
      funext k
      by_cases hk : k = i
      · subst hk; simp [flipq, h1]
      · simp [flipq, Function.update_of_ne hk, h2 k hk]
  by_cases h : y = flipq i x
  · rw [if_pos h, if_pos (hiff.mp h).1, if_pos (hiff.mp h).2, mul_one]
  · rw [if_neg h]
    by_cases h1 : y i = x i + 1
    · have : ¬ ∀ k, k ≠ i → x k = y k := fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      simp [this]
    · simp [h1]

theorem mul_X_apply {n : ℕ} (M : Mat n) (i : Fin n) (x y : Qubits n) :
    (M * pauli (Xs i)) x y = M x (flipq i y) := by
  simp only [Matrix.mul_apply, pauliX_apply, mul_ite, mul_one, mul_zero]
  have : ∀ z, (y = flipq i z) ↔ (z = flipq i y) := by
    intro z; constructor
    · rintro rfl; rw [flipq_flipq]
    · rintro rfl; rw [flipq_flipq]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem X_mul_apply {n : ℕ} (M : Mat n) (i : Fin n) (x y : Qubits n) :
    (pauli (Xs i) * M) x y = M (flipq i x) y := by
  simp only [Matrix.mul_apply, pauliX_apply, ite_mul, one_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem mul_Z_apply {n : ℕ} (M : Mat n) (i : Fin n) (x y : Qubits n) :
    (M * pauli (Zs i)) x y = M x y * pauliSingle 3 (y i) (y i) := by
  simp only [Matrix.mul_apply, pauliZ_apply, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem Z_mul_apply {n : ℕ} (M : Mat n) (i : Fin n) (x y : Qubits n) :
    (pauli (Zs i) * M) x y = pauliSingle 3 (x i) (x i) * M x y := by
  simp only [Matrix.mul_apply, pauliZ_apply, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem kernel_scalar {n : ℕ} (M : Mat n) (hX : ∀ i, M * pauli (Xs i) = pauli (Xs i) * M)
    (hZ : ∀ i, M * pauli (Zs i) = pauli (Zs i) * M) : M = M 0 0 • (1 : Mat n) := by
  have hoff : ∀ x y, x ≠ y → M x y = 0 := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have := congrFun (congrFun (hZ i) x) y
    rw [mul_Z_apply, Z_mul_apply] at this
    have hd : pauliSingle 3 (y i) (y i) ≠ pauliSingle 3 (x i) (x i) := by
      revert hi; generalize x i = a; generalize y i = b
      intro hi; fin_cases a <;> fin_cases b <;> simp_all [pauliSingle] <;> norm_num
    have h2 : M x y * (pauliSingle 3 (y i) (y i) - pauliSingle 3 (x i) (x i)) = 0 := by
      rw [mul_sub, this]; ring
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hd
  have hflip : ∀ i x, M (flipq i x) (flipq i x) = M x x := by
    intro i x
    have := congrFun (congrFun (hX i) x) (flipq i x)
    rw [mul_X_apply, X_mul_apply, flipq_flipq] at this
    exact this.symm
  have hconst : ∀ S : Finset (Fin n), ∀ x : Qubits n, (∀ k, k ∉ S → x k = 0) → M x x = M 0 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      have : x = 0 := funext fun k => hx k (Finset.notMem_empty k)
      rw [this]
    | insert a S haS ih =>
      intro x hx
      have hx' : ∀ k, k ∉ S → Function.update x a 0 k = 0 := by
        intro k hk
        by_cases hka : k = a
        · subst hka; simp
        · rw [Function.update_of_ne hka]; exact hx k (by simp [hka, hk])
      have e := ih _ hx'
      by_cases hxa : x a = 0
      · have : Function.update x a 0 = x := by
          rw [← hxa]; exact Function.update_eq_self a x
        rw [this] at e; exact e
      · have : flipq a (Function.update x a 0) = x := by
          funext k
          by_cases hka : k = a
          · subst hka; simp [flipq]
            revert hxa; generalize x k = c; revert c; decide
          · simp [flipq, Function.update_of_ne hka]
        rw [← this, hflip]; exact e
  ext x y
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h; rw [if_pos rfl, mul_one]; exact hconst Finset.univ x (fun k hk => absurd (Finset.mem_univ k) hk)
  · rw [if_neg h, mul_zero]; exact hoff x y h

theorem scalar_mem_center {n : ℕ} (V : SU n) (c : ℂ) (h : (V : Mat n) = c • (1 : Mat n)) :
    V ∈ Subgroup.center (SU n) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  change (g : Mat n) * (V : Mat n) = (V : Mat n) * (g : Mat n)
  rw [h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem img_self_comm {n : ℕ} (V : SU n) {p : Fin n → Fin 4} {s : ℂ}
    (hs : (V : Mat n) * pauli p * star (V : Mat n) = s • pauli p) :
    (V : Mat n) * pauli p = s • (pauli p * (V : Mat n)) := by
  have : (V : Mat n) * pauli p = ((V : Mat n) * pauli p * star (V : Mat n)) * (V : Mat n) := by
    rw [mul_assoc _ (star _), SU_star_mul, mul_one]
  rw [this, hs, smul_mul_assoc]

def wl (b1 b2 : Bool) : Fin 4 := if b1 then (if b2 then 2 else 3) else (if b2 then 1 else 0)

theorem la_wl_1 (b1 b2 : Bool) : la (wl b1 b2) 1 = if b1 then 1 else 0 := by revert b1 b2; decide
theorem la_wl_3 (b1 b2 : Bool) : la (wl b1 b2) 3 = if b2 then 1 else 0 := by revert b1 b2; decide

theorem sign_pm (s : ℂ) (h : s * s = 1) : s = 1 ∨ s = -1 := mul_self_eq_one_iff.mp h

theorem kernel {n : ℕ} (V : SU n) (h : ∀ i : Fin n, Img (V : Mat n) (Xs i) (Xs i) ∧ Img (V : Mat n) (Zs i) (Zs i)) :
    ∃ (c : ℂ) (w : Fin n → Fin 4), (V : Mat n) = c • pauli w := by
  choose hx hz using h
  choose s hs using hx
  choose t ht using hz
  let w : Fin n → Fin 4 := fun i => wl (decide (s i = -1)) (decide (t i = -1))
  let M : Mat n := (V : Mat n) * pauli w
  have key : ∀ (q : Fin n → Fin 4) (σ : ℂ) (hq : (V : Mat n) * pauli q = σ • (pauli q * (V : Mat n)))
      (hσ : σ = 1 ∨ σ = -1) (hw : om w q = 1 ↔ σ = -1), M * pauli q = pauli q * M := by
    intro q σ hq hσ hw
    simp only [M]
    rw [mul_assoc, pauli_swap' w q, mul_smul_comm, ← mul_assoc, hq, smul_mul_assoc, smul_smul, mul_assoc]
    have : (if om w q = 1 then (-1 : ℂ) else 1) * σ = 1 := by
      rcases hσ with h1 | h1
      · have : ¬ om w q = 1 := fun h' => by rw [hw.mp h'] at h1; norm_num at h1
        rw [if_neg this, h1]; ring
      · rw [if_pos (hw.mpr h1), h1]; ring
    rw [this, one_smul]
  have hM : M = M 0 0 • (1 : Mat n) := by
    apply kernel_scalar
    · intro i
      refine key (Xs i) (s i) (img_self_comm V (hs i)) (sign_pm _ (img_sq V (hs i))) ?_
      rw [Xs, om_single_right]
      simp only [w, la_wl_1]
      by_cases h : s i = -1 <;> simp [h]
    · intro i
      refine key (Zs i) (t i) (img_self_comm V (ht i)) (sign_pm _ (img_sq V (ht i))) ?_
      rw [Zs, om_single_right]
      simp only [w, la_wl_3]
      by_cases h : t i = -1 <;> simp [h]
  refine ⟨M 0 0, w, ?_⟩
  have : (V : Mat n) = M * pauli w := by simp only [M]; rw [mul_assoc, pauli_sq, mul_one]
  rw [this]; nth_rewrite 1 [hM]; rw [smul_mul_assoc, one_mul]

def genSet (n : ℕ) : Set (Cl n) :=
  {U : Cl n | (∃ p : PauliIndex n, ((U : SU n) : Mat n) = rotation p.val (Real.pi / 4)) ∨
      (U : SU n) ∈ Subgroup.center (SU n)}

theorem rotCl_mem_gen {n : ℕ} (w : Fin n → Fin 4) (hw : w ≠ 0) : rotCl w hw ∈ Subgroup.closure (genSet n) :=
  Subgroup.subset_closure (Or.inl ⟨⟨w, hw⟩, rfl⟩)

theorem cliff_img_cm {n : ℕ} (g : Cl n) (p : Fin n → Fin 4) : ∃ q, Img (cm g) p q :=
  cliff_img (g : SU n) g.2 p

theorem om_inv_cm {n : ℕ} (g : Cl n) {p p' q q' : Fin n → Fin 4}
    (hp : Img (cm g) p p') (hq : Img (cm g) q q') : om p' q' = om p q :=
  om_invariant (g : SU n) hp hq

theorem elim {n : ℕ} (H : Subgroup (Cl n)) (hH : ∀ w (hw : w ≠ 0), rotCl w hw ∈ H) (U : Cl n) :
    ∀ j ≤ n, ∃ g ∈ H, ∀ i : Fin n, i.val < j → Img (cm (g * U)) (Xs i) (Xs i) ∧ Img (cm (g * U)) (Zs i) (Zs i) := by
  intro j
  induction j with
  | zero => intro _; exact ⟨1, H.one_mem, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    obtain ⟨g, hg, hfix⟩ := ih (by omega)
    set J : Fin n := ⟨j, by omega⟩ with hJ
    set S : Fin n → Prop := fun i => j ≤ i.val with hS
    have hSJ : S J := le_refl j
    set F : (Fin n → Fin 4) → Prop := fun f => ∃ i : Fin n, i.val < j ∧ (f = Xs i ∨ f = Zs i) with hF
    have hiJ : ∀ i : Fin n, i.val < j → i ≠ J := fun i hi h => by rw [h] at hi; exact lt_irrefl _ hi
    have hOkF : ∀ w, SuppIn S w → ∀ f, F f → om w f ≠ 1 := by
      rintro w hw f ⟨i, hi, rfl | rfl⟩
      · rw [Xs, om_single_right, hw i (by simp [hS]; omega), la_zero_left]; exact zero_ne_one
      · rw [Zs, om_single_right, hw i (by simp [hS]; omega), la_zero_left]; exact zero_ne_one
    set V := g * U with hV
    have hVF : ∀ f, F f → Img (cm V) f f := by
      rintro f ⟨i, hi, rfl | rfl⟩
      · exact (hfix i hi).1
      · exact (hfix i hi).2
    have supp_of : ∀ (W : Cl n) (p p' : Fin n → Fin 4), (∀ f, F f → Img (cm W) f f) → Img (cm W) p p' →
        SuppIn S p → SuppIn S p' := by
      intro W p p' hW hp hSp i hi
      have hi' : i.val < j := by simp [hS] at hi; omega
      apply zero_of_om
      · rw [om_inv_cm W hp (hW _ ⟨i, hi', Or.inl rfl⟩), Xs, om_single_right, hSp i hi, la_zero_left]
      · rw [om_inv_cm W hp (hW _ ⟨i, hi', Or.inr rfl⟩), Zs, om_single_right, hSp i hi, la_zero_left]
    have hSX : SuppIn S (Xs J) := suppIn_single S J hSJ 1
    have hSZ : SuppIn S (Zs J) := suppIn_single S J hSJ 3
    have hXZ : om (Xs J) (Zs J) = 1 := by rw [Xs, Zs, om_single_single, if_pos rfl]; rfl
    obtain ⟨u, hu⟩ := cliff_img_cm V (Xs J)
    obtain ⟨v, hv⟩ := cliff_img_cm V (Zs J)
    have huv : om u v = 1 := by rw [om_inv_cm V hu hv, hXZ]
    have hu0 : u ≠ 0 := by rintro rfl; rw [om_zero_left] at huv; exact zero_ne_one huv
    have hSu : SuppIn S u := supp_of V _ _ hVF hu hSX
    have rA : TReach (SuppIn S) u (Xs J) := lemmaA S _ (fun w hw => hw) u (Xs J) hu0 (Xs_ne_zero J) hSu hSX
    obtain ⟨r1, hr1, hr1F, hr1u⟩ := realize H hH F (SuppIn S) (fun w hw _ => hOkF w hw) rA
    set V1 := r1 * V with hV1
    have hV1F : ∀ f, F f → Img (cm V1) f f := fun f hf => img_comp (hVF f hf) (hr1F f hf)
    have hV1X : Img (cm V1) (Xs J) (Xs J) := img_comp hu hr1u
    obtain ⟨v', hv'⟩ := cliff_img_cm r1 v
    have hV1Z : Img (cm V1) (Zs J) v' := img_comp hv hv'
    have hXv' : om (Xs J) v' = 1 := by rw [om_inv_cm V1 hV1X hV1Z, hXZ]
    have hSv' : SuppIn S v' := supp_of V1 _ _ hV1F hV1Z hSZ
    have rB := lemmaB S J hSJ v' hXv' hSv'
    obtain ⟨r2, hr2, hr2F, hr2v⟩ := realize H hH (fun f => F f ∨ f = Xs J)
      (fun w => SuppIn S w ∧ om w (Xs J) = 0) (by
        rintro w ⟨hw, hwX⟩ _ f (hf | rfl)
        · exact hOkF w hw f hf
        · rw [hwX]; exact zero_ne_one) rB
    refine ⟨r2 * r1 * g, H.mul_mem (H.mul_mem hr2 hr1) hg, fun i hi => ?_⟩
    have e : r2 * r1 * g * U = r2 * V1 := by rw [hV1, hV]; group
    rw [e]
    by_cases hij : i.val < j
    · exact ⟨img_comp (hV1F _ ⟨i, hij, Or.inl rfl⟩) (hr2F _ (Or.inl ⟨i, hij, Or.inl rfl⟩)),
        img_comp (hV1F _ ⟨i, hij, Or.inr rfl⟩) (hr2F _ (Or.inl ⟨i, hij, Or.inr rfl⟩))⟩
    · have : i = J := by ext; simp [hJ]; omega
      subst this
      exact ⟨img_comp hV1X (hr2F _ (Or.inr rfl)), img_comp hV1Z hr2v⟩

theorem cl_mem_of_scalar_pauli {n : ℕ} (H : Subgroup (Cl n)) (hH : ∀ w (hw : w ≠ 0), rotCl w hw ∈ H)
    (hC : ∀ V : Cl n, (V : SU n) ∈ Subgroup.center (SU n) → V ∈ H)
    (V : Cl n) (c : ℂ) (w : Fin n → Fin 4) (hV : cm V = c • pauli w) : V ∈ H := by
  by_cases hw : w = 0
  · subst hw
    exact hC V (scalar_mem_center (V : SU n) c (by rw [← pauli_zero]; exact hV))
  · set r := rotCl w hw
    have hz : cm (V * r⁻¹ * r⁻¹) = (c * -Complex.I) • (1 : Mat n) := by
      rw [cm_mul, cm_mul, cm_inv, hV]
      change c • pauli w * star (rotation w (Real.pi / 4)) * star (rotation w (Real.pi / 4)) = _
      rw [star_rotation, mul_assoc, rotation_mul, show -(Real.pi / 4) + -(Real.pi / 4) = -(Real.pi / 2) by ring]
      unfold rotation
      rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp only [Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_neg, Complex.ofReal_one]
      rw [smul_mul_assoc, mul_smul_comm, pauli_sq, smul_smul]
      congr 1; ring
    have hzH : V * r⁻¹ * r⁻¹ ∈ H := hC _ (scalar_mem_center _ _ hz)
    have e : V = V * r⁻¹ * r⁻¹ * r * r := by group
    rw [e]
    exact H.mul_mem (H.mul_mem hzH (hH w hw)) (hH w hw)

theorem closure_rotations {n : ℕ} : Subgroup.closure (genSet n) = ⊤ := by
  set H := Subgroup.closure (genSet n)
  have hH : ∀ w (hw : w ≠ 0), rotCl w hw ∈ H := rotCl_mem_gen
  have hC : ∀ V : Cl n, (V : SU n) ∈ Subgroup.center (SU n) → V ∈ H :=
    fun V hV => Subgroup.subset_closure (Or.inr hV)
  rw [eq_top_iff]
  intro U _
  obtain ⟨g, hg, hfix⟩ := elim H hH U n le_rfl
  obtain ⟨c, w, hcw⟩ := kernel ((g * U : Cl n) : SU n) (fun i => hfix i i.2)
  have hgU : g * U ∈ H := cl_mem_of_scalar_pauli H hH hC _ c w hcw
  have e : U = g⁻¹ * (g * U) := by group
  rw [e]
  exact H.mul_mem (H.inv_mem hg) hgU

end ConstGapCircuits.CGENLib
end


open scoped ComplexOrder
noncomputable section
namespace ConstGapCircuits.CGENLib
open ConstGapCircuits ConstGapCircuits.CG Matrix

theorem cl_ext {n : ℕ} {a b : Cl n} (h : cm a = cm b) : a = b := Subtype.ext (Subtype.ext h)

theorem cm_rotCl {n : ℕ} (w : Fin n → Fin 4) (hw : w ≠ 0) : cm (rotCl w hw) = rotation w (Real.pi / 4) := rfl

theorem cm_mul_star {n : ℕ} (g : Cl n) : cm g * star (cm g) = 1 := SU_mul_star (g : SU n)

theorem pauli_supp_comm {n : ℕ} (S : Finset (Fin n)) (p : Fin n → Fin 4) (hp : ∀ i, i ∉ S → p i = 0)
    (A : Mat n) (hA : supportedMatrix Sᶜ A) : pauli p * A = A * pauli p := by
  obtain ⟨B, hB⟩ := hA
  have hP0 : ∀ x z : Qubits n, (∃ i, i ∉ S ∧ x i ≠ z i) → pauli p x z = 0 := by
    rintro x z ⟨i, hiS, hi⟩
    unfold pauli
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hp i hiS]; simp [pauliSingle, Matrix.one_apply, hi]
  have hA0 : ∀ z y : Qubits n, (∃ i, i ∈ S ∧ z i ≠ y i) → A z y = 0 := by
    rintro z y ⟨i, hiS, hi⟩
    rw [hB, if_neg]
    intro h; exact hi (h i (by simpa using hiS))
  ext x y
  simp only [Matrix.mul_apply]
  set m : Qubits n := fun i => if i ∈ S then y i else x i with hm
  set m' : Qubits n := fun i => if i ∈ S then x i else y i with hm'
  rw [Finset.sum_eq_single m, Finset.sum_eq_single m']
  · have e1 : A m y = B (fun i => x i) (fun i => y i) := by
      rw [hB, if_pos]
      · congr 1; funext i; simp [hm, Finset.mem_compl.mp i.2]
      · intro i hi; simp only [hm]; rw [if_pos (by simpa using hi)]
    have e2 : A x m' = B (fun i => x i) (fun i => y i) := by
      rw [hB, if_pos]
      · congr 1; funext i; simp [hm', Finset.mem_compl.mp i.2]
      · intro i hi; simp only [hm']; rw [if_pos (by simpa using hi)]
    have e3 : pauli p x m = pauli p m' y := by
      unfold pauli
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : i ∈ S
      · simp [hm, hm', hi]
      · simp [hm, hm', hi, hp i hi, pauliSingle, Matrix.one_apply]
    rw [e1, e2, e3, mul_comm]
  · intro z _ hz
    by_cases h : ∃ i, i ∉ S ∧ z i ≠ y i
    · rw [hP0 z y h, mul_zero]
    · push Not at h
      have : ∃ i, i ∈ S ∧ x i ≠ z i := by
        by_contra h'; push Not at h'
        apply hz; funext i; by_cases hi : i ∈ S
        · simp [hm', hi, h' i hi]
        · simp [hm', hi, h i hi]
      rw [hA0 x z this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro z _ hz
    by_cases h : ∃ i, i ∉ S ∧ x i ≠ z i
    · rw [hP0 x z h, zero_mul]
    · push Not at h
      have : ∃ i, i ∈ S ∧ z i ≠ y i := by
        by_contra h'; push Not at h'
        apply hz; funext i; by_cases hi : i ∈ S
        · simp [hm, hi, h' i hi]
        · simp [hm, hi, (h i hi).symm]
      rw [hA0 z y this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mem_localClifford_iff {n : ℕ} (S : Finset (Fin n)) (U : Cl n) :
    U ∈ (localClifford S).toSubgroup ↔ ∀ A : Mat n, supportedMatrix Sᶜ A → cm U * A = A * cm U := Iff.rfl

theorem rotCl_mem_local {n : ℕ} (S : Finset (Fin n)) (w : Fin n → Fin 4) (hw : w ≠ 0)
    (hS : ∀ i, i ∉ S → w i = 0) : rotCl w hw ∈ (localClifford S).toSubgroup := by
  rw [mem_localClifford_iff]
  intro A hA
  change rotation w (Real.pi / 4) * A = A * rotation w (Real.pi / 4)
  unfold rotation
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    pauli_supp_comm S w hS A hA]

theorem scalar_mem_local {n : ℕ} (S : Finset (Fin n)) (U : Cl n) (c : ℂ) (h : cm U = c • (1 : Mat n)) :
    U ∈ (localClifford S).toSubgroup := by
  rw [mem_localClifford_iff]
  intro A _
  rw [h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

theorem center_scalar {n : ℕ} (V : SU n) (hV : V ∈ Subgroup.center (SU n)) :
    (V : Mat n) = (V : Mat n) 0 0 • (1 : Mat n) := by
  have hcomm : ∀ (q : Fin n → Fin 4) (hq : q ≠ 0), (V : Mat n) * pauli q = pauli q * (V : Mat n) := by
    intro q hq
    have h := congrArg Subtype.val ((Subgroup.mem_center_iff.mp hV) (rotSU q hq (Real.pi / 4)))
    change rotation q (Real.pi / 4) * (V : Mat n) = (V : Mat n) * rotation q (Real.pi / 4) at h
    unfold rotation at h
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h
    have h2 := add_left_cancel h
    have hb : (Complex.I * (Real.sin (Real.pi / 4) : ℂ)) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero ?_
      rw [Complex.ofReal_ne_zero, Real.sin_pi_div_four]; positivity
    have h3 := congrArg (fun M => (Complex.I * (Real.sin (Real.pi / 4) : ℂ))⁻¹ • M) h2
    simp only [smul_smul, inv_mul_cancel₀ hb, one_smul] at h3
    exact h3.symm
  exact kernel_scalar _ (fun i => hcomm _ (Xs_ne_zero i)) (fun i => hcomm _ (Zs_ne_zero i))

theorem rot_conj_mem {n : ℕ} (H : Subgroup (Cl n)) (g : Cl n) (hg : g ∈ H) (p q : Fin n → Fin 4)
    (hp : p ≠ 0) (hq : q ≠ 0) (himg : Img (cm g) p q) : rotCl p hp ∈ H ↔ rotCl q hq ∈ H := by
  obtain ⟨s, hs⟩ := himg
  have hss := sign_pm s (img_sq (g : SU n) hs)
  have hconj : cm (g * rotCl p hp * g⁻¹) =
      (Real.cos (Real.pi / 4) : ℂ) • (1 : Mat n) + (Complex.I * Real.sin (Real.pi / 4)) • (s • pauli q) := by
    rw [cm_mul, cm_mul, cm_inv, cm_rotCl]
    unfold rotation
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, cm_mul_star]
    rw [hs]
  rcases hss with rfl | rfl
  · have e : g * rotCl p hp * g⁻¹ = rotCl q hq := by
      apply cl_ext; rw [hconj, one_smul, cm_rotCl]; rfl
    constructor
    · intro h; rw [← e]; exact H.mul_mem (H.mul_mem hg h) (H.inv_mem hg)
    · intro h
      have : rotCl p hp = g⁻¹ * rotCl q hq * g := by rw [← e]; group
      rw [this]; exact H.mul_mem (H.mul_mem (H.inv_mem hg) h) hg
  · have e : g * rotCl p hp * g⁻¹ = (rotCl q hq)⁻¹ := by
      apply cl_ext; rw [hconj, cm_inv, cm_rotCl, star_rotation]
      unfold rotation
      rw [Real.cos_neg, Real.sin_neg, neg_one_smul, smul_neg, ← neg_smul]
      congr 2; push_cast; ring
    constructor
    · intro h; rw [← inv_mem_iff (H := H), ← e]; exact H.mul_mem (H.mul_mem hg h) (H.inv_mem hg)
    · intro h
      have : rotCl p hp = g⁻¹ * (rotCl q hq)⁻¹ * g := by rw [← e]; group
      rw [this]; exact H.mul_mem (H.mul_mem (H.inv_mem hg) (H.inv_mem h)) hg

theorem transfer {n : ℕ} (H : Subgroup (Cl n)) (Ok : (Fin n → Fin 4) → Prop)
    (hH : ∀ w (hw : w ≠ 0), Ok w → rotCl w hw ∈ H) {a b : Fin n → Fin 4} (hr : TReach Ok a b) (ha : a ≠ 0) :
    b ≠ 0 ∧ ((∀ h, rotCl a h ∈ H) ↔ (∀ h, rotCl b h ∈ H)) := by
  induction hr with
  | refl => exact ⟨ha, Iff.rfl⟩
  | tail _ hs ih =>
    obtain ⟨hb, hiff⟩ := ih
    obtain ⟨w, hw, hw0, rfl⟩ := hs
    have hT := T_ne_zero w _ hb
    refine ⟨hT, hiff.trans ⟨fun h _ => ?_, fun h _ => ?_⟩⟩
    · exact (rot_conj_mem H _ (hH w hw0 hw) _ _ hb hT (img_rot w _)).mp (h hb)
    · exact (rot_conj_mem H _ (hH w hw0 hw) _ _ hb hT (img_rot w _)).mpr (h hT)

def patch {n : ℕ} (e : Finset (Fin n)) (p u : Fin n → Fin 4) : Fin n → Fin 4 := fun i => if i ∈ e then u i else p i

theorem T_patch {n : ℕ} (e : Finset (Fin n)) (p u w : Fin n → Fin 4) (hw : SuppIn (· ∈ e) w) :
    T w (patch e p u) = patch e p (T w u) := by
  have hom : om w (patch e p u) = om w u := by
    unfold om; refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : i ∈ e
    · simp [patch, hi]
    · rw [hw i hi, la_zero_left, la_zero_left]
  have hpm : pmul w (patch e p u) = patch e p (pmul w u) := by
    funext i
    by_cases hi : i ∈ e
    · simp [patch, pmul, hi]
    · simp only [patch, pmul, hi, if_false, hw i hi]
      generalize p i = c; revert c; decide
  unfold T
  rw [hom]
  split_ifs with h
  · exact hpm
  · rfl

theorem lift_patch {n : ℕ} (e : Finset (Fin n)) (Ok : (Fin n → Fin 4) → Prop)
    (hOk : ∀ w, SuppIn (· ∈ e) w → Ok w) (p : Fin n → Fin 4) {u v : Fin n → Fin 4}
    (hr : TReach (SuppIn (· ∈ e)) u v) : TReach Ok (patch e p u) (patch e p v) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨w, hw, hw0, rfl⟩ := hs
    exact ih.tail ⟨w, hOk w hw, hw0, (T_patch e p _ w hw).symm⟩

theorem mem_edge {n : ℕ} (j : Fin (n - 1)) (i : Fin n) :
    i ∈ edgeSupport n j ↔ i.val = j.val ∨ i.val = j.val + 1 := by
  simp [edgeSupport, Fin.ext_iff]

theorem sweep {n : ℕ} (hn : 2 ≤ n) (H : Subgroup (Cl n))
    (hedge : ∀ (j : Fin (n - 1)) w (hw : w ≠ 0), SuppIn (· ∈ edgeSupport n j) w → rotCl w hw ∈ H) :
    ∀ k : ℕ, ∀ p (hp : p ≠ 0), (∀ i : Fin n, k ≤ i.val → p i = 0) → rotCl p hp ∈ H := by
  set Ok : (Fin n → Fin 4) → Prop := fun w => ∃ j : Fin (n - 1), SuppIn (· ∈ edgeSupport n j) w with hOk
  have hH : ∀ w (hw : w ≠ 0), Ok w → rotCl w hw ∈ H := by
    rintro w hw ⟨j, hj⟩; exact hedge j w hw hj
  intro k
  induction k with
  | zero =>
    intro p hp hb; exact absurd (funext fun i => hb i (Nat.zero_le _)) hp
  | succ k ih =>
    intro p hp hb
    by_cases hk1 : k ≤ 1
    · apply hedge ⟨0, by omega⟩ p hp
      intro i hi
      have hi' : ¬ (i ∈ edgeSupport n ⟨0, by omega⟩) := hi
      rw [mem_edge] at hi'
      exact hb i (by simp at hi'; omega)
    by_cases hkn : n ≤ k
    · exact ih p hp (fun i _ => hb i (by have := i.2; omega))
    set K : Fin n := ⟨k, by omega⟩ with hK
    by_cases hpk : p K = 0
    · refine ih p hp (fun i hi => ?_)
      by_cases hik : i.val = k
      · have : i = K := Fin.ext hik
        rw [this]; exact hpk
      · exact hb i (by omega)
    set j : Fin (n - 1) := ⟨k - 1, by omega⟩ with hj
    set e := edgeSupport n j with he
    set J : Fin n := ⟨k - 1, by omega⟩ with hJ
    have hJe : J ∈ e := by rw [he, mem_edge]; left; rfl
    have hKe : K ∈ e := by rw [he, mem_edge]; right; simp [hK, hj]; omega
    set u : Fin n → Fin 4 := fun i => if i ∈ e then p i else 0 with hu
    have hu0 : u ≠ 0 := by
      intro h; have := congrFun h K; simp [hu, hKe] at this; exact hpk this
    have hSu : SuppIn (· ∈ e) u := by intro i hi; simp [hu, hi]
    have rA : TReach (SuppIn (· ∈ e)) u (Xs J) :=
      lemmaA (· ∈ e) _ (fun w hw => hw) u (Xs J) hu0 (Xs_ne_zero J) hSu (suppIn_single _ J hJe 1)
    have rL := lift_patch e Ok (fun w hw => ⟨j, hw⟩) p rA
    have hpu : patch e p u = p := by funext i; by_cases hi : i ∈ e <;> simp [patch, hu, hi]
    rw [hpu] at rL
    obtain ⟨hne, hiff⟩ := transfer H Ok hH rL hp
    refine (hiff.mpr (fun h => ih _ h (fun i hi => ?_))) hp
    by_cases hie : i ∈ e
    · have hiv : i.val = k := by
        rw [he, mem_edge] at hie; simp [hj] at hie; omega
      have hiJ : i ≠ J := by intro h; rw [h] at hiv; simp [hJ] at hiv; omega
      simp [patch, hie, Xs, Pi.single_eq_of_ne hiJ]
    · have hik : i.val ≠ k := by
        intro h; apply hie; have : i = K := Fin.ext h
        rw [this]; exact hKe
      simp only [patch, hie, if_false]
      exact hb i (by omega)

theorem closure_edges {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.closure (⋃ j : Fin (n - 1), ((localClifford (edgeSupport n j)).toSubgroup : Set (Cl n))) = ⊤ := by
  set H := Subgroup.closure (⋃ j : Fin (n - 1), ((localClifford (edgeSupport n j)).toSubgroup : Set (Cl n)))
  have hsub : ∀ j U, U ∈ (localClifford (edgeSupport n j)).toSubgroup → U ∈ H :=
    fun j U hU => Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨j, hU⟩)
  have hedge : ∀ (j : Fin (n - 1)) w (hw : w ≠ 0), SuppIn (· ∈ edgeSupport n j) w → rotCl w hw ∈ H :=
    fun j w hw hS => hsub j _ (rotCl_mem_local _ w hw hS)
  have hall : ∀ w (hw : w ≠ 0), rotCl w hw ∈ H :=
    fun w hw => sweep hn H hedge n w hw (fun i hi => absurd i.2 (by omega))
  rw [eq_top_iff, ← closure_rotations (n := n), Subgroup.closure_le]
  rintro U (⟨⟨p, hp⟩, hU⟩ | hU)
  · have : U = rotCl p hp := cl_ext hU
    rw [this]; exact hall p hp
  · exact hsub ⟨0, by omega⟩ U (scalar_mem_local _ U _ (center_scalar _ hU))

end ConstGapCircuits.CGENLib
end

open scoped ComplexOrder
open ConstGapCircuits

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    Subgroup.closure (⋃ j : Fin (n - 1), ((localClifford (edgeSupport n j)).toSubgroup : Set (Cl n))) = ⊤ :=
  ConstGapCircuits.CGENLib.closure_edges hn
