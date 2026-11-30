-- Prove2me | solution 1 for GL2QFT.Circuits.sk_cliffordT_isInstructionSet
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T17:18:47.517032+00:00
-- url     : https://prove2.me/submissions/e25fe131-f7ea-41f4-9a2d-53cfb8dd22ef

import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model

set_option autoImplicit false

noncomputable section

open Classical
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms SKAlgorithm.Qudit

namespace GL2QFT_SK_IsInstr_Aux

@[ext]
structure Quat where
  w : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def quatMat (q : Quat) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.w : ℂ) - (q.z : ℂ) * Complex.I, -(q.y : ℂ) - (q.x : ℂ) * Complex.I;
     (q.y : ℂ) - (q.x : ℂ) * Complex.I, (q.w : ℂ) + (q.z : ℂ) * Complex.I]

def quatMul (a b : Quat) : Quat :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

def quatConj (a : Quat) : Quat := ⟨a.w, -a.x, -a.y, -a.z⟩
def quatSub (a b : Quat) : Quat := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩
def quatNormSq (a : Quat) : ℝ := a.w ^ 2 + a.x ^ 2 + a.y ^ 2 + a.z ^ 2

lemma quatNormSq_nonneg (a : Quat) : 0 ≤ quatNormSq a := by
  unfold quatNormSq; positivity

lemma quatNormSq_mul (a b : Quat) : quatNormSq (quatMul a b) = quatNormSq a * quatNormSq b := by
  unfold quatNormSq quatMul; ring

lemma quatNormSq_conj (a : Quat) : quatNormSq (quatConj a) = quatNormSq a := by
  unfold quatNormSq quatConj; ring

lemma quatMat_sub (a b : Quat) : quatMat (quatSub a b) = quatMat a - quatMat b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat, quatSub] <;> ring

private lemma mat2_mul (a b c d e f g h : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_eq_quatMat (a b c d : ℂ) (q : Quat)
    (h00 : a = (q.w : ℂ) - (q.z : ℂ) * Complex.I)
    (h01 : b = -(q.y : ℂ) - (q.x : ℂ) * Complex.I)
    (h10 : c = (q.y : ℂ) - (q.x : ℂ) * Complex.I)
    (h11 : d = (q.w : ℂ) + (q.z : ℂ) * Complex.I) :
    !![a, b; c, d] = quatMat q := by
  subst h00 h01 h10 h11; rfl

private lemma quatMat_real (r : ℝ) :
    quatMat ⟨r, 0, 0, 0⟩ = Matrix.diagonal (fun _ => (r : ℂ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]

lemma quatMat_mul (a b : Quat) : quatMat (quatMul a b) = quatMat a * quatMat b := by
  dsimp only [quatMat]
  rw [mat2_mul]
  symm
  apply mat2_eq_quatMat <;> dsimp only [quatMul] <;> push_cast <;> ring_nf <;> rw [Complex.I_sq] <;> ring

lemma quatMat_conj (a : Quat) : quatMat (quatConj a) = (quatMat a).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, quatConj, Matrix.conjTranspose_apply]

lemma quatMat_conj_mul_self (a : Quat) :
    (quatMat a).conjTranspose * quatMat a = Matrix.diagonal (fun _ => (quatNormSq a : ℂ)) := by
  rw [← quatMat_conj, ← quatMat_mul,
    show quatMul (quatConj a) a = ⟨quatNormSq a, 0, 0, 0⟩ by
      ext <;> dsimp only [quatMul, quatConj, quatNormSq] <;> ring,
    quatMat_real]

lemma quatMat_mul_conj (a : Quat) :
    quatMat a * (quatMat a).conjTranspose = Matrix.diagonal (fun _ => (quatNormSq a : ℂ)) := by
  rw [← quatMat_conj, ← quatMat_mul,
    show quatMul a (quatConj a) = ⟨quatNormSq a, 0, 0, 0⟩ by
      ext <;> dsimp only [quatMul, quatConj, quatNormSq] <;> ring,
    quatMat_real]

lemma quatMat_det (a : Quat) : Matrix.det (quatMat a) = (quatNormSq a : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [quatMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, quatNormSq]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

lemma quatMat_mem_su (a : Quat) (ha : quatNormSq a = 1) :
    quatMat a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    change quatMat a * (quatMat a).conjTranspose = 1
    rw [quatMat_mul_conj, ha]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [quatMat_det, ha]; simp

def quatSU (a : Quat) (ha : quatNormSq a = 1) : SU 2 :=
  ⟨quatMat a, quatMat_mem_su a ha⟩

private lemma quatSU_congr {a b : Quat} {ha : quatNormSq a = 1} {hb : quatNormSq b = 1}
    (h : a = b) : quatSU a ha = quatSU b hb := by
  subst h; rfl

lemma quatSU_one : quatSU ⟨1, 0, 0, 0⟩ (by simp [quatNormSq]) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatSU, quatMat]

lemma quatSU_mul (a b : Quat) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1)
    (hab : quatNormSq (quatMul a b) = 1) :
    quatSU a ha * quatSU b hb = quatSU (quatMul a b) hab := by
  ext i j; simp [quatSU, quatMat_mul]

lemma quatSU_inv (a : Quat) (ha : quatNormSq a = 1) (hac : quatNormSq (quatConj a) = 1) :
    (quatSU a ha)⁻¹ = quatSU (quatConj a) hac := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  have h : (quatSU a ha * quatSU (quatConj a) hac : SU 2) = 1 := by
    ext r c
    change (quatMat a * quatMat (quatConj a)) r c = (1 : Matrix (Fin 2) (Fin 2) ℂ) r c
    rw [quatMat_conj, quatMat_mul_conj, ha]
    fin_cases r <;> fin_cases c <;> simp
  exact congrFun (congrFun (congrArg Subtype.val h) i) j

lemma specNorm_quatMat (a : Quat) : specNorm (quatMat a) = Real.sqrt (quatNormSq a) := by
  unfold specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  have hmul : ‖quatMat a‖ * ‖quatMat a‖ = quatNormSq a := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, quatMat_conj_mul_self, Matrix.l2_opNorm_diagonal]
    have hnn : 0 ≤ quatNormSq a := quatNormSq_nonneg a
    rw [Pi.norm_def]
    simp only [Finset.sup_const (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)]
    change ((‖((quatNormSq a : ℝ) : ℂ)‖₊ : ℝ) : ℝ) = quatNormSq a
    simp only [coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [← Real.sqrt_sq (norm_nonneg (quatMat a)), sq, hmul]

lemma opDist_quatSU (a b : Quat) (ha : quatNormSq a = 1) (hb : quatNormSq b = 1) :
    opDist (quatSU a ha) (quatSU b hb) = Real.sqrt (quatNormSq (quatSub a b)) := by
  unfold opDist quatSU
  rw [← quatMat_sub, specNorm_quatMat]

lemma opDist_self (A : SU 2) : opDist A A = 0 := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [sub_self, norm_zero]

lemma opDist_symm (A B : SU 2) : opDist A B = opDist B A := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [← neg_sub, norm_neg]

lemma opDist_triangle (A B C : SU 2) : opDist A C ≤ opDist A B + opDist B C := by
  unfold opDist specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

def suToQuat (U : SU 2) : Quat :=
  ⟨(U.1 0 0).re, -(U.1 0 1).im, -(U.1 0 1).re, -(U.1 0 0).im⟩

lemma suToQuat_mat (U : SU 2) : quatMat (suToQuat U) = U.1 := by
  have h1 : U.1.conjTranspose * U.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2.1
  have hdet : Matrix.det U.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have h2 : U.1 * Matrix.adjugate U.1 = 1 := by
    rw [Matrix.mul_adjugate, hdet, one_smul]
  have hadj : U.1.conjTranspose = Matrix.adjugate U.1 := by
    calc U.1.conjTranspose = U.1.conjTranspose * 1 := (Matrix.mul_one _).symm
      _ = U.1.conjTranspose * (U.1 * Matrix.adjugate U.1) := by rw [h2]
      _ = (U.1.conjTranspose * U.1) * Matrix.adjugate U.1 := by rw [Matrix.mul_assoc]
      _ = 1 * Matrix.adjugate U.1 := by rw [h1]
      _ = Matrix.adjugate U.1 := Matrix.one_mul _
  have h00 : U.1 1 1 = star (U.1 0 0) := by
    have h := congrFun (congrFun hadj 0) 0
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using h.symm
  have h10 : U.1 1 0 = -star (U.1 0 1) := by
    have h := congrFun (congrFun hadj 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have := congrArg star h
    simpa using this
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quatMat, suToQuat, h10, h00]

lemma suToQuat_normSq (U : SU 2) : quatNormSq (suToQuat U) = 1 := by
  have hdet : Matrix.det U.1 = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
  have hd : (quatNormSq (suToQuat U) : ℂ) = 1 := by
    rw [← quatMat_det, suToQuat_mat, hdet]
  exact Complex.ofReal_injective (by simpa using hd)

lemma suToQuat_eq (U : SU 2) : quatSU (suToQuat U) (suToQuat_normSq U) = U := by
  ext i j; exact congrFun (congrFun (suToQuat_mat U) i) j

lemma suToQuat_quatSU (q : Quat) (hq : quatNormSq q = 1) : suToQuat (quatSU q hq) = q := by
  ext <;> simp [suToQuat, quatSU, quatMat]

lemma specNorm_su (U : SU 2) : specNorm (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [← suToQuat_mat U, specNorm_quatMat, suToQuat_normSq U, Real.sqrt_one]

lemma opDist_mul_le (A B C D : SU 2) :
    opDist (A * B) (C * D) ≤ opDist A C + opDist B D := by
  unfold opDist
  have heq : ((A * B : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) - (C * D : SU 2) =
      ((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B + C * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D) := by
    change (A.1 * B.1 - C.1 * D.1) = (A.1 - C.1) * B.1 + C.1 * (B.1 - D.1)
    rw [sub_mul, mul_sub]; abel
  unfold specNorm
  let _ : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.instL2OpNormedAddCommGroup
  rw [heq]
  have h1 := norm_add_le
    (((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B)
    ((C : Matrix (Fin 2) (Fin 2) ℂ) * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D))
  have h2 : ‖((A : Matrix (Fin 2) (Fin 2) ℂ) - C) * B‖ ≤
      ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - C‖ * ‖(B : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    Matrix.l2_opNorm_mul _ _
  have h3 : ‖(C : Matrix (Fin 2) (Fin 2) ℂ) * ((B : Matrix (Fin 2) (Fin 2) ℂ) - D)‖ ≤
      ‖(C : Matrix (Fin 2) (Fin 2) ℂ)‖ * ‖(B : Matrix (Fin 2) (Fin 2) ℂ) - D‖ :=
    Matrix.l2_opNorm_mul _ _
  have hB : ‖(B : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := specNorm_su B
  have hC : ‖(C : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := specNorm_su C
  rw [hB, mul_one] at h2
  rw [hC, one_mul] at h3
  linarith

lemma opDist_pow_le (A B : SU 2) (m : ℕ) : opDist (A ^ m) (B ^ m) ≤ m * opDist A B := by
  induction m with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      rw [opDist_self]
  | succ m ih =>
      rw [pow_succ, pow_succ]
      have h := opDist_mul_le (A ^ m) A (B ^ m) B
      push_cast
      linarith


def gateQuat : Fin 6 → Quat
  | 0 => ⟨0, -1, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 0, -1⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨(2 + Real.sqrt 2) / 4, -Real.sqrt 2 / 4, (Real.sqrt 2 - 2) / 4, Real.sqrt 2 / 4⟩
  | 5 => ⟨(2 + Real.sqrt 2) / 4, Real.sqrt 2 / 4, (2 - Real.sqrt 2) / 4, -Real.sqrt 2 / 4⟩

lemma gateQuat_normSq (i : Fin 6) : quatNormSq (gateQuat i) = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; norm_num
  · dsimp only [gateQuat, quatNormSq]; ring_nf; rw [h2]; norm_num
  · dsimp only [gateQuat, quatNormSq]; ring_nf; rw [h2]; norm_num

def gateSU (i : Fin 6) : SU 2 := quatSU (gateQuat i) (gateQuat_normSq i)

def G : Finset (SU 2) := Finset.image gateSU Finset.univ

lemma gateSU_mem_G (i : Fin 6) : gateSU i ∈ G :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

lemma gateSU_inv_eq (i : Fin 6) :
    (gateSU i)⁻¹ = match i with
      | 0 => gateSU 1 | 1 => gateSU 0 | 2 => gateSU 3 | 3 => gateSU 2
      | 4 => gateSU 5 | 5 => gateSU 4 := by
  have hconj : ∀ j : Fin 6, quatConj (gateQuat j) = gateQuat (match j with
      | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4) := by
    intro j
    fin_cases j
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · ext <;> norm_num [quatConj, gateQuat]
    · refine Quat.ext rfl (by dsimp only [quatConj, gateQuat]; ring)
        (by dsimp only [quatConj, gateQuat]; ring) (by dsimp only [quatConj, gateQuat]; ring)
    · refine Quat.ext rfl (by dsimp only [quatConj, gateQuat]; ring)
        (by dsimp only [quatConj, gateQuat]; ring) (by dsimp only [quatConj, gateQuat]; ring)
  have hc := (quatNormSq_conj (gateQuat i)).trans (gateQuat_normSq i)
  fin_cases i <;>
    exact (quatSU_inv _ (gateQuat_normSq _) hc).trans (quatSU_congr (hconj _))


/-! ### 1.3 Proof of IsInstructionSet G -/

def rotAxis (u : ℝ × ℝ × ℝ) (θ : ℝ) : Quat :=
  ⟨Real.cos θ, Real.sin θ * u.1, Real.sin θ * u.2.1, Real.sin θ * u.2.2⟩

lemma rotAxis_normSq {u : ℝ × ℝ × ℝ} (hu : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1) (θ : ℝ) :
    quatNormSq (rotAxis u θ) = 1 := by
  unfold quatNormSq rotAxis
  calc Real.cos θ ^ 2 + (Real.sin θ * u.1) ^ 2 + (Real.sin θ * u.2.1) ^ 2 + (Real.sin θ * u.2.2) ^ 2
      = Real.cos θ ^ 2 + Real.sin θ ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by ring
    _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by rw [hu, mul_one]
    _ = 1 := Real.cos_sq_add_sin_sq θ

def rotSU (u : ℝ × ℝ × ℝ) (hu : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1) (θ : ℝ) : SU 2 :=
  quatSU (rotAxis u θ) (rotAxis_normSq hu θ)

lemma rotSU_mul {u : ℝ × ℝ × ℝ} (hu : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1) (θ₁ θ₂ : ℝ) :
    rotSU u hu θ₁ * rotSU u hu θ₂ = rotSU u hu (θ₁ + θ₂) := by
  have hm : quatMul (rotAxis u θ₁) (rotAxis u θ₂) = rotAxis u (θ₁ + θ₂) := by
    ext <;> simp only [quatMul, rotAxis, Real.cos_add, Real.sin_add]
    · calc Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * u.1 * (Real.sin θ₂ * u.1) -
            Real.sin θ₁ * u.2.1 * (Real.sin θ₂ * u.2.1) -
            Real.sin θ₁ * u.2.2 * (Real.sin θ₂ * u.2.2)
          = Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by ring
        _ = Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ := by rw [hu, mul_one]
    · ring
    · ring
    · ring
  have hmul : quatSU (rotAxis u θ₁) (rotAxis_normSq hu θ₁) *
      quatSU (rotAxis u θ₂) (rotAxis_normSq hu θ₂) =
      quatSU (quatMul (rotAxis u θ₁) (rotAxis u θ₂))
        (by rw [quatNormSq_mul, rotAxis_normSq hu, rotAxis_normSq hu, mul_one]) :=
    quatSU_mul _ _ _ _ _
  ext i j
  have h1 := congrFun (congrFun (congrArg Subtype.val hmul) i) j
  have h2 := congrFun (congrFun (congrArg quatMat hm) i) j
  exact h1.trans h2

lemma rotSU_zero {u : ℝ × ℝ × ℝ} (hu : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1) :
    rotSU u hu 0 = 1 := by
  rw [rotSU, ← quatSU_one]
  congr 1
  ext <;> simp [rotAxis]

lemma rotSU_pow {u : ℝ × ℝ × ℝ} (hu : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1) (θ : ℝ) (n : ℕ) :
    (rotSU u hu θ) ^ n = rotSU u hu (n * θ) := by
  induction n with
  | zero => simp [rotSU_zero]
  | succ n ih =>
      rw [pow_succ, ih, rotSU_mul]
      congr 1
      push_cast
      ring

lemma one_sub_cos_le (x : ℝ) : 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have h : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h2 : Real.cos x = Real.cos (2 * (x / 2)) := by congr 1; ring
    rw [h2, Real.cos_two_mul]
    nlinarith [Real.cos_sq_add_sin_sq (x / 2)]
  rw [h]
  refine ⟨by positivity, ?_⟩
  have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hs2 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (x / 2)), sq_abs (x / 2), abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
  linarith

lemma abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ x ^ 2 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → t - Real.sin t ≤ t ^ 2 := by
    intro t ht
    let g : ℝ → ℝ := fun y => y ^ 2 - y + Real.sin y
    let g' : ℝ → ℝ := fun y => 2 * y - 1 + Real.cos y
    have hg' : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y => by
      simpa [g, g'] using ((hasDerivAt_pow 2 y).fun_sub (hasDerivAt_id y)).fun_add (Real.hasDerivAt_sin y)
    have hg'' : ∀ y : ℝ, HasDerivAt g' (2 - Real.sin y) y := fun y => by
      have h1 : HasDerivAt (fun y : ℝ => 2 * y - 1) 2 y := by
        simpa using ((hasDerivAt_id y).const_mul 2).sub_const 1
      simpa [g', sub_eq_add_neg] using h1.fun_add (Real.hasDerivAt_cos y)
    have hg'_mono : MonotoneOn g' (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hg'' y).continuousAt.continuousWithinAt)
        (fun y _ => (hg'' y).differentiableAt.differentiableWithinAt)
        (fun y _ => by rw [(hg'' y).deriv]; linarith [Real.neg_one_le_sin y, Real.sin_le_one y])
    have hg'_nonneg : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ g' y := fun y hy => by
      have h0 : g' 0 = 0 := by simp [g']
      rw [← h0]; exact hg'_mono (Set.mem_Ici.mpr le_rfl) hy hy
    have hg_mono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hg' y).continuousAt.continuousWithinAt)
        (fun y _ => (hg' y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hg' y).deriv]; exact hg'_nonneg y (interior_subset hy))
    have h0 : g 0 = 0 := by simp [g]
    have hres := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht
    rw [h0] at hres
    dsimp [g] at hres
    linarith
  rcases le_or_gt 0 x with hx | hx
  · have h1 := hnonneg x hx
    have h2 : Real.sin x ≤ x := Real.sin_le hx
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hx' : 0 ≤ -x := by linarith
    have h1 := hnonneg (-x) hx'
    have h2 : Real.sin (-x) ≤ -x := Real.sin_le hx'
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma rotSU_opDist_le {u : ℝ × ℝ × ℝ} (hu : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1) (θ₁ θ₂ : ℝ) :
    opDist (rotSU u hu θ₁) (rotSU u hu θ₂) ≤ |θ₁ - θ₂| := by
  rw [rotSU, rotSU, opDist_quatSU]
  have hns : quatNormSq (quatSub (rotAxis u θ₁) (rotAxis u θ₂)) =
      2 * (1 - Real.cos (θ₁ - θ₂)) := by
    unfold quatNormSq quatSub rotAxis
    have h1 : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ * u.1 - Real.sin θ₂ * u.1) ^ 2 +
        (Real.sin θ₁ * u.2.1 - Real.sin θ₂ * u.2.1) ^ 2 +
        (Real.sin θ₁ * u.2.2 - Real.sin θ₂ * u.2.2) ^ 2 =
        (Real.cos θ₁ - Real.cos θ₂) ^ 2 +
          (Real.sin θ₁ - Real.sin θ₂) ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) := by ring
    rw [h1, hu, mul_one, Real.cos_sub]
    nlinarith [Real.cos_sq_add_sin_sq θ₁, Real.cos_sq_add_sin_sq θ₂]
  rw [hns]
  have hcos := (one_sub_cos_le (θ₁ - θ₂)).2
  have hsq : 2 * (1 - Real.cos (θ₁ - θ₂)) ≤ (θ₁ - θ₂) ^ 2 := by linarith
  exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq_eq_abs])

lemma seqUnitary_pow (g : SU 2) (k : ℕ) : seqUnitary (List.replicate k g) = g ^ k := by
  induction k with
  | zero => simp [seqUnitary]
  | succ k _ => simp [seqUnitary, List.replicate_succ, pow_succ']

private def vQuat : Quat := quatMul (gateQuat 4) (gateQuat 4)

private lemma vQuat_eq :
    vQuat = ⟨(-1 + 2 * Real.sqrt 2) / 4, -(1 + Real.sqrt 2) / 4, -1 / 4, (1 + Real.sqrt 2) / 4⟩ := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext <;> simp only [vQuat, quatMul, gateQuat] <;> ring_nf <;> rw [h2] <;> ring

private lemma vQuat_normSq : quatNormSq vQuat = 1 := by
  rw [vQuat, quatNormSq_mul, gateQuat_normSq, mul_one]

private def vSU : SU 2 := quatSU vQuat vQuat_normSq

private lemma vSU_eq : vSU = gateSU 4 * gateSU 4 := by
  rw [gateSU, quatSU_mul _ _ _ _ vQuat_normSq]; rfl

private lemma vQuat_w_lt_one : vQuat.w < 1 ∧ -1 < vQuat.w := by
  rw [vQuat_eq]
  have hs : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor <;> linarith

private def vR : ℝ := Real.sqrt (vQuat.x ^ 2 + vQuat.y ^ 2 + vQuat.z ^ 2)

private lemma vR_sq : vR ^ 2 = 1 - vQuat.w ^ 2 := by
  have h := vQuat_normSq
  unfold quatNormSq at h
  rw [vR, Real.sq_sqrt (by positivity)]
  linarith

private lemma vR_pos : 0 < vR := by
  rw [vR, Real.sqrt_pos]
  have hw := vQuat_w_lt_one
  have h := vQuat_normSq
  unfold quatNormSq at h
  nlinarith

private def vAxis : ℝ × ℝ × ℝ := (vQuat.x / vR, vQuat.y / vR, vQuat.z / vR)

private lemma vAxis_norm : vAxis.1 ^ 2 + vAxis.2.1 ^ 2 + vAxis.2.2 ^ 2 = 1 := by
  have hne : vR ≠ 0 := vR_pos.ne'
  have hsq : vR ^ 2 = vQuat.x ^ 2 + vQuat.y ^ 2 + vQuat.z ^ 2 := by
    rw [vR, Real.sq_sqrt (by positivity)]
  simp only [vAxis]
  field_simp
  linarith

private def vAlpha : ℝ := Real.arccos vQuat.w

private lemma vSU_eq_rot : vSU = rotSU vAxis vAxis_norm vAlpha := by
  ext i j
  have hcos : Real.cos vAlpha = vQuat.w := Real.cos_arccos vQuat_w_lt_one.2.le vQuat_w_lt_one.1.le
  have hsin : Real.sin vAlpha = vR := by
    rw [vAlpha, Real.sin_arccos, ← vR_sq, Real.sqrt_sq vR_pos.le]
  have hq : rotAxis vAxis vAlpha = vQuat := by
    have hne : vR ≠ 0 := vR_pos.ne'
    ext <;> simp [rotAxis, vAxis, hcos, hsin] <;> field_simp
  exact congrFun (congrFun (congrArg quatMat hq.symm) i) j

private def pqRec : ℕ → ℤ × ℤ
  | 0 => (2, 0)
  | 1 => (-1, 2)
  | n + 2 =>
      let a := pqRec (n + 1)
      let b := pqRec n
      (-a.1 + 4 * a.2 - 4 * b.1, 2 * a.1 - a.2 - 4 * b.2)

private lemma pqRec_spec (n : ℕ) :
    (2 : ℝ) ^ n * (2 * Real.cos (n * vAlpha)) = (pqRec n).1 + (pqRec n).2 * Real.sqrt 2 := by
  have hcos : Real.cos vAlpha = (-1 + 2 * Real.sqrt 2) / 4 := by
    rw [vAlpha, Real.cos_arccos vQuat_w_lt_one.2.le vQuat_w_lt_one.1.le, vQuat_eq]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · simp [pqRec]
    · simp [pqRec, hcos]; ring
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have htrig : Real.cos (((k + 2 : ℕ) : ℝ) * vAlpha) =
          2 * Real.cos vAlpha * Real.cos (((k + 1 : ℕ) : ℝ) * vAlpha) - Real.cos ((k : ℝ) * vAlpha) := by
        have ha : ((k + 2 : ℕ) : ℝ) * vAlpha = ((k + 1 : ℕ) : ℝ) * vAlpha + vAlpha := by push_cast; ring
        have hs : (k : ℝ) * vAlpha = ((k + 1 : ℕ) : ℝ) * vAlpha - vAlpha := by push_cast; ring
        rw [ha, hs, Real.cos_add, Real.cos_sub]
        ring
      rw [htrig]
      have hstep : (2 : ℝ) ^ (k + 2) * (2 * (2 * Real.cos vAlpha * Real.cos (((k + 1 : ℕ) : ℝ) * vAlpha) -
          Real.cos ((k : ℝ) * vAlpha))) =
          (-1 + 2 * Real.sqrt 2) * ((2 : ℝ) ^ (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * vAlpha))) -
          4 * ((2 : ℝ) ^ k * (2 * Real.cos ((k : ℝ) * vAlpha))) := by
        rw [hcos]; ring
      rw [hstep, ih1, ih0]
      simp only [pqRec]
      push_cast
      ring_nf
      rw [h2]
      ring

private lemma pqRec_fst_odd (n : ℕ) (hn : 1 ≤ n) : (pqRec n).1 % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · omega
    · simp [pqRec]
    · rcases k with _ | k'
      · simp [pqRec]
      · have ih1 := ih (k' + 2) (by omega) (by omega)
        have ih0 := ih (k' + 1) (by omega) (by omega)
        simp only [pqRec]
        omega

private lemma cos_nat_mul_vAlpha_ne_one {n : ℕ} (hn : 1 ≤ n) : Real.cos (n * vAlpha) ≠ 1 := by
  intro hcos
  have hs := pqRec_spec n
  rw [hcos, mul_one] at hs
  have hodd := pqRec_fst_odd n hn
  have hsub : ((pqRec n).2 : ℝ) * Real.sqrt 2 = ((2 ^ (n + 1) - (pqRec n).1 : ℤ) : ℝ) := by
    push_cast
    linarith [pow_succ (2 : ℝ) n]
  have hne_num : (2 : ℤ) ^ (n + 1) - (pqRec n).1 ≠ 0 := by
    have heven : (2 : ℤ) ^ (n + 1) % 2 = 0 := by
      rw [pow_succ]; omega
    omega
  have hne_den : (pqRec n).2 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_mul] at hsub
    have hz : ((2 ^ (n + 1) - (pqRec n).1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by simpa using hsub.symm
    exact hne_num (Int.cast_injective hz)
  have hrat : Real.sqrt 2 = (((2 ^ (n + 1) - (pqRec n).1 : ℤ) / ((pqRec n).2 : ℤ) : ℚ) : ℝ) := by
    push_cast
    have hd : ((pqRec n).2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne_den
    refine (eq_div_iff hd).mpr ?_
    rw [mul_comm]
    push_cast at hsub ⊢
    exact hsub
  exact irrational_sqrt_two ⟨_, hrat.symm⟩

private lemma dense_vSU (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, opDist (rotSU vAxis vAxis_norm θ) (vSU ^ k) < ε := by
  obtain ⟨tau, htau_def⟩ : ∃ x : ℝ, x = 2 * Real.pi := ⟨_, rfl⟩
  have htau : 0 < tau := htau_def ▸ Real.two_pi_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (tau / ε)
  have hM_pos : 0 < M := by
    by_contra h0
    have : M = 0 := by omega
    subst this; simp only [Nat.cast_zero] at hM; linarith only [hM, div_pos htau hε]
  let wrap (x : ℝ) : ℝ := x - tau * ⌊x / tau⌋
  have hwrap_ge : ∀ x, 0 ≤ wrap x := fun x => by
    dsimp only [wrap]
    have h1 := Int.floor_le (x / tau)
    rw [le_div_iff₀ htau] at h1
    linarith only [h1]
  have hwrap_lt : ∀ x, wrap x < tau := fun x => by
    dsimp only [wrap]
    have h1 := Int.lt_floor_add_one (x / tau)
    rw [div_lt_iff₀ htau] at h1
    linarith only [h1]
  let bucket (i : Fin (M + 1)) : Fin M :=
    ⟨min (M - 1) ⌊(M : ℝ) * wrap (i.1 * vAlpha) / tau⌋.toNat, by omega⟩
  obtain ⟨a, b, hab, hbeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt bucket (by simp only [Fintype.card_fin, Nat.lt_succ_self])
  have hne_val : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hbeq.symm hne_val.symm (by omega)
  let d : ℕ := b.1 - a.1
  have hd_pos : 1 ≤ d := by omega
  have hbucket_lt : ∀ i : Fin (M + 1), ⌊(M : ℝ) * wrap (i.1 * vAlpha) / tau⌋.toNat < M := fun i => by
    have hnn : 0 ≤ (M : ℝ) * wrap (i.1 * vAlpha) / tau :=
      div_nonneg (mul_nonneg (Nat.cast_pos.mpr hM_pos).le (hwrap_ge _)) htau.le
    have hltM : (M : ℝ) * wrap (i.1 * vAlpha) / tau < M := by
      rw [div_lt_iff₀ htau]
      exact mul_lt_mul_of_pos_left (hwrap_lt _) (Nat.cast_pos.mpr hM_pos)
    have hfl : ⌊(M : ℝ) * wrap (i.1 * vAlpha) / tau⌋ < M := Int.floor_lt.mpr (by exact_mod_cast hltM)
    have hfl_nn : 0 ≤ ⌊(M : ℝ) * wrap (i.1 * vAlpha) / tau⌋ := Int.floor_nonneg.mpr hnn
    omega
  have hval_eq : ⌊(M : ℝ) * wrap (a.1 * vAlpha) / tau⌋.toNat =
      ⌊(M : ℝ) * wrap (b.1 * vAlpha) / tau⌋.toNat := by
    have ha := hbucket_lt a
    have hb := hbucket_lt b
    have h1 := congrArg Fin.val hbeq
    dsimp only [bucket] at h1
    omega
  let j : ℕ := ⌊(M : ℝ) * wrap (a.1 * vAlpha) / tau⌋.toNat
  have hj_bound : ∀ i : Fin (M + 1), ⌊(M : ℝ) * wrap (i.1 * vAlpha) / tau⌋.toNat = j →
      (j : ℝ) * (tau / M) ≤ wrap (i.1 * vAlpha) ∧ wrap (i.1 * vAlpha) < ((j : ℝ) + 1) * (tau / M) := by
    intro i hi
    have hnn : 0 ≤ (M : ℝ) * wrap (i.1 * vAlpha) / tau :=
      div_nonneg (mul_nonneg (Nat.cast_pos.mpr hM_pos).le (hwrap_ge _)) htau.le
    have hfl_nn : 0 ≤ ⌊(M : ℝ) * wrap (i.1 * vAlpha) / tau⌋ := Int.floor_nonneg.mpr hnn
    have hij : ((j : ℤ) : ℝ) = ((⌊(M : ℝ) * wrap (i.1 * vAlpha) / tau⌋ : ℤ) : ℝ) := by
      rw [← hi]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hle := Int.floor_le ((M : ℝ) * wrap (i.1 * vAlpha) / tau)
    have hlt' := Int.lt_floor_add_one ((M : ℝ) * wrap (i.1 * vAlpha) / tau)
    rw [← hij] at hle hlt'
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    constructor
    · rw [le_div_iff₀ htau] at hle
      have hle' : (j : ℝ) * tau ≤ (M : ℝ) * wrap (i.1 * vAlpha) := by exact_mod_cast hle
      calc (j : ℝ) * (tau / M) = ((j : ℝ) * tau) / M := by ring
        _ ≤ wrap (i.1 * vAlpha) := (div_le_iff₀' hMp).mpr hle'
    · rw [div_lt_iff₀ htau] at hlt'
      have hlt'' : (M : ℝ) * wrap (i.1 * vAlpha) < ((j : ℝ) + 1) * tau := by exact_mod_cast hlt'
      calc wrap (i.1 * vAlpha) < (((j : ℝ) + 1) * tau) / M := (lt_div_iff₀' hMp).mpr hlt''
        _ = ((j : ℝ) + 1) * (tau / M) := by ring
  have hja := hj_bound a rfl
  have hjb := hj_bound b hval_eq.symm
  have hdiff_wrap : |wrap (b.1 * vAlpha) - wrap (a.1 * vAlpha)| < tau / M := by
    rw [abs_lt]; constructor <;> linarith only [hja.1, hja.2, hjb.1, hjb.2]
  let m : ℤ := ⌊(b.1 : ℝ) * vAlpha / tau⌋ - ⌊(a.1 : ℝ) * vAlpha / tau⌋
  let δ : ℝ := (d : ℝ) * vAlpha - (m : ℝ) * tau
  have hδ_eq : δ = wrap (b.1 * vAlpha) - wrap (a.1 * vAlpha) := by
    have hd_cast : (d : ℝ) = (b.1 : ℝ) - (a.1 : ℝ) := by
      dsimp only [d]; rw [Nat.cast_sub hlt.le]
    dsimp only [δ, wrap, m]
    rw [hd_cast]; push_cast; ring
  have hδ_lt : |δ| < tau / M := hδ_eq ▸ hdiff_wrap
  have hδ_lt_ε : |δ| < ε := hδ_lt.trans ((div_lt_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hε).mp hM))
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have heq : (d : ℝ) * vAlpha = (m : ℝ) * tau := by linarith only [h0]
    have hcos1 : Real.cos ((d : ℝ) * vAlpha) = 1 := by
      rw [heq, htau_def, Real.cos_int_mul_two_pi]
    exact cos_nat_mul_vAlpha_ne_one hd_pos hcos1
  have happrox_mod : ∃ (k : ℕ) (l : ℤ), |k * δ - (θ - l * tau)| ≤ |δ| := by
    rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
    · let y := tau - wrap θ
      have hy_pos : 0 < y := by dsimp only [y]; linarith only [hwrap_lt θ]
      let k := ⌊y / (-δ)⌋.toNat
      have hk_nn : 0 ≤ ⌊y / (-δ)⌋ := Int.floor_nonneg.mpr (div_nonneg hy_pos.le (by linarith only [hneg]))
      have hk_cast : (k : ℝ) = (⌊y / (-δ)⌋ : ℤ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
      have h1 := Int.floor_le (y / (-δ))
      have h2 := Int.lt_floor_add_one (y / (-δ))
      rw [← hk_cast] at h1 h2
      have h1' : (k : ℝ) * (-δ) ≤ y := (le_div_iff₀ (by linarith only [hneg])).mp h1
      have h2' : y < ((k : ℝ) + 1) * (-δ) := (div_lt_iff₀ (by linarith only [hneg])).mp h2
      refine ⟨k, 1 + ⌊θ / tau⌋, ?_⟩
      rw [abs_of_neg hneg]
      have hsub : (k : ℝ) * δ - (θ - ((1 + ⌊θ / tau⌋ : ℤ) : ℝ) * tau) = y - (k : ℝ) * (-δ) := by
        dsimp only [y, wrap]; push_cast; ring
      rw [hsub, abs_of_nonneg (by linarith only [h1'])]
      linarith only [h2']
    · let y := wrap θ
      have hy_nn : 0 ≤ y := hwrap_ge θ
      let k := ⌊y / δ⌋.toNat
      have hk_nn : 0 ≤ ⌊y / δ⌋ := Int.floor_nonneg.mpr (div_nonneg hy_nn hpos.le)
      have hk_cast : (k : ℝ) = (⌊y / δ⌋ : ℤ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
      have h1 := Int.floor_le (y / δ)
      have h2 := Int.lt_floor_add_one (y / δ)
      rw [← hk_cast] at h1 h2
      have h1' : (k : ℝ) * δ ≤ y := (le_div_iff₀ hpos).mp h1
      have h2' : y < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hpos).mp h2
      refine ⟨k, ⌊θ / tau⌋, ?_⟩
      rw [abs_of_pos hpos]
      have hsub : (k : ℝ) * δ - (θ - (⌊θ / tau⌋ : ℝ) * tau) = -(y - (k : ℝ) * δ) := by
        dsimp only [y, wrap]; ring
      rw [hsub, abs_neg, abs_of_nonneg (by linarith only [h1'])]
      linarith only [h2']
  obtain ⟨k, l, hkl⟩ := happrox_mod
  refine ⟨k * d, ?_⟩
  rw [vSU_eq_rot, rotSU_pow]
  have hrot_per : ∀ (x : ℝ) (z : ℤ), rotSU vAxis vAxis_norm (x + z * tau) = rotSU vAxis vAxis_norm x := by
    intro x z
    ext r c
    have hc : Real.cos (x + z * tau) = Real.cos x := by
      rw [htau_def]; exact Real.cos_add_int_mul_two_pi x z
    have hs : Real.sin (x + z * tau) = Real.sin x := by
      rw [htau_def]; exact Real.sin_add_int_mul_two_pi x z
    have hq : rotAxis vAxis (x + z * tau) = rotAxis vAxis x := by
      ext <;> simp only [rotAxis, hc, hs]
    exact congrFun (congrFun (congrArg quatMat hq) r) c
  have hper1 : rotSU vAxis vAxis_norm (((k * d : ℕ) : ℝ) * vAlpha) =
      rotSU vAxis vAxis_norm (k * δ) := by
    have heq : (((k * d : ℕ) : ℝ) * vAlpha) = k * δ + (k * m : ℤ) * tau := by
      dsimp only [δ]; push_cast; ring
    rw [heq, hrot_per]
  have hper2 : rotSU vAxis vAxis_norm θ = rotSU vAxis vAxis_norm (θ - l * tau) := by
    have heq : θ = (θ - l * tau) + l * tau := by ring
    conv_lhs => rw [heq, hrot_per]
  rw [hper1, hper2]
  exact (rotSU_opDist_le vAxis_norm _ _).trans_lt (by rw [abs_sub_comm]; exact hkl.trans_lt hδ_lt_ε)

private lemma z_conj_rot (u : ℝ × ℝ × ℝ) (hu : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1) (θ : ℝ) :
    gateSU 2 * rotSU u hu θ * (gateSU 2)⁻¹ =
      rotSU (-u.1, -u.2.1, u.2.2) (by nlinarith) θ := by
  have hinv := gateSU_inv_eq 2
  dsimp at hinv
  rw [hinv, gateSU, gateSU, rotSU, rotSU]
  rw [quatSU_mul _ _ _ _ (by rw [quatNormSq_mul, gateQuat_normSq, rotAxis_normSq hu, one_mul])]
  rw [quatSU_mul _ _ _ _ (by rw [quatNormSq_mul, quatNormSq_mul, gateQuat_normSq, rotAxis_normSq hu, gateQuat_normSq, one_mul, mul_one])]
  ext r c
  have hm : quatMul (quatMul (gateQuat 2) (rotAxis u θ)) (gateQuat 3) =
      rotAxis (-u.1, -u.2.1, u.2.2) θ := by
    ext <;> simp [quatMul, gateQuat, rotAxis]
  exact congrFun (congrFun (congrArg quatMat hm) r) c

private lemma x_conj_rot (u : ℝ × ℝ × ℝ) (hu : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1) (θ : ℝ) :
    gateSU 0 * rotSU u hu θ * (gateSU 0)⁻¹ =
      rotSU (u.1, -u.2.1, -u.2.2) (by nlinarith) θ := by
  have hinv := gateSU_inv_eq 0
  dsimp at hinv
  rw [hinv, gateSU, gateSU, rotSU, rotSU]
  rw [quatSU_mul _ _ _ _ (by rw [quatNormSq_mul, gateQuat_normSq, rotAxis_normSq hu, one_mul])]
  rw [quatSU_mul _ _ _ _ (by rw [quatNormSq_mul, quatNormSq_mul, gateQuat_normSq, rotAxis_normSq hu, gateQuat_normSq, one_mul, mul_one])]
  ext r c
  have hm : quatMul (quatMul (gateQuat 0) (rotAxis u θ)) (gateQuat 1) =
      rotAxis (u.1, -u.2.1, -u.2.2) θ := by
    ext <;> simp [quatMul, gateQuat, rotAxis]
  exact congrFun (congrFun (congrArg quatMat hm) r) c

private lemma zAxis_norm : (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1 := by norm_num
private lemma xAxis_norm : (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by norm_num

private lemma sq_le_of_abs_le {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs x, sq, sq]
  exact mul_self_le_mul_self (abs_nonneg x) h

private lemma trotter_quat_bound (s u a b : ℝ) (hu : u ^ 2 ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    Real.sqrt ((1 - 2 * Real.sin s ^ 2 * u ^ 2 - Real.cos (2 * u * s)) ^ 2 +
      (Real.sin (2 * s) * u - Real.sin (2 * u * s)) ^ 2 +
      (2 * Real.sin s ^ 2 * a * u) ^ 2 + (-2 * Real.sin s ^ 2 * b * u) ^ 2) ≤ 10 * s ^ 2 := by
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hsin_sq : Real.sin s ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs s]; exact sq_le_of_abs_le Real.abs_sin_le_abs
  have hu_abs : |u| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr hu
  have hcos_2u : |1 - Real.cos (2 * u * s)| ≤ 2 * s ^ 2 := by
    have h1 := (one_sub_cos_le (2 * u * s)).2
    have h0 := (one_sub_cos_le (2 * u * s)).1
    rw [abs_of_nonneg h0]
    have hmul := mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs2_nn)
    linarith only [h1, hmul]
  have h2u_sin_diff : |Real.sin (2 * u * s) - 2 * u * s| ≤ 4 * s ^ 2 := by
    have h1 := abs_sin_sub_le (2 * u * s)
    have hmul := mul_le_mul_of_nonneg_right hu (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hs2_nn)
    linarith only [h1, hmul]
  have h2_sin_diff : |Real.sin (2 * s) - 2 * s| ≤ 4 * s ^ 2 :=
    (abs_sin_sub_le (2 * s)).trans_eq (by ring)
  have h2u_sq : 2 * Real.sin s ^ 2 * u ^ 2 ≤ 2 * s ^ 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hsin_sq (by norm_num : (0 : ℝ) ≤ 2)) hu
      (sq_nonneg u) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs2_nn)).trans_eq (mul_one _)
  have hw : |1 - 2 * Real.sin s ^ 2 * u ^ 2 - Real.cos (2 * u * s)| ≤ 4 * s ^ 2 := by
    have h2 : |2 * Real.sin s ^ 2 * u ^ 2| ≤ 2 * s ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg u))]
      exact h2u_sq
    calc |1 - 2 * Real.sin s ^ 2 * u ^ 2 - Real.cos (2 * u * s)|
        = |(1 - Real.cos (2 * u * s)) - 2 * Real.sin s ^ 2 * u ^ 2| := by ring_nf
      _ ≤ |1 - Real.cos (2 * u * s)| + |2 * Real.sin s ^ 2 * u ^ 2| := abs_sub _ _
      _ ≤ 4 * s ^ 2 := by linarith only [hcos_2u, h2]
  have hprod_bound : ∀ c : ℝ, |c| ≤ 1 → |2 * Real.sin s ^ 2 * c * u| ≤ 2 * s ^ 2 := by
    intro c hc
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg (Real.sin s))]
    have hcu : |c| * |u| ≤ 1 := mul_le_one₀ hc (abs_nonneg u) hu_abs
    have hsc : 2 * Real.sin s ^ 2 * |c| ≤ 2 * Real.sin s ^ 2 :=
      mul_le_of_le_one_right (mul_nonneg (by norm_num) (sq_nonneg _)) hc
    have hscu : 2 * Real.sin s ^ 2 * |c| * |u| ≤ 2 * Real.sin s ^ 2 :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (abs_nonneg c)) hu_abs |>.trans hsc
    linarith only [hscu, hsin_sq]
  have hpa : |2 * Real.sin s ^ 2 * a * u| ≤ 2 * s ^ 2 := hprod_bound a ha
  have hpb : |-2 * Real.sin s ^ 2 * b * u| ≤ 2 * s ^ 2 := by
    rw [show -2 * Real.sin s ^ 2 * b * u = -(2 * Real.sin s ^ 2 * b * u) by ring, abs_neg]
    exact hprod_bound b hb
  have hpz : |Real.sin (2 * s) * u - Real.sin (2 * u * s)| ≤ 8 * s ^ 2 := by
    have hmul : |Real.sin (2 * s) - 2 * s| * |u| ≤ 4 * s ^ 2 :=
      (mul_le_mul h2_sin_diff hu_abs (abs_nonneg u) (mul_nonneg (by norm_num) hs2_nn)).trans_eq (mul_one _)
    calc |Real.sin (2 * s) * u - Real.sin (2 * u * s)|
        = |(Real.sin (2 * s) - 2 * s) * u - (Real.sin (2 * u * s) - 2 * u * s)| := by ring_nf
      _ ≤ |(Real.sin (2 * s) - 2 * s) * u| + |Real.sin (2 * u * s) - 2 * u * s| := abs_sub _ _
      _ = |Real.sin (2 * s) - 2 * s| * |u| + |Real.sin (2 * u * s) - 2 * u * s| := by rw [abs_mul]
      _ ≤ 8 * s ^ 2 := by linarith only [hmul, h2u_sin_diff]
  have hnorm : (1 - 2 * Real.sin s ^ 2 * u ^ 2 - Real.cos (2 * u * s)) ^ 2 +
      (Real.sin (2 * s) * u - Real.sin (2 * u * s)) ^ 2 +
      (2 * Real.sin s ^ 2 * a * u) ^ 2 + (-2 * Real.sin s ^ 2 * b * u) ^ 2 ≤ (10 * s ^ 2) ^ 2 := by
    have w2 := sq_le_of_abs_le hw
    have z2 := sq_le_of_abs_le hpz
    have a2 := sq_le_of_abs_le hpa
    have b2 := sq_le_of_abs_le hpb
    linarith only [w2, z2, a2, b2, sq_nonneg (s ^ 2)]
  exact (Real.sqrt_le_sqrt hnorm).trans_eq (Real.sqrt_sq (mul_nonneg (by norm_num) hs2_nn))

private lemma trotter_z_step (s : ℝ) :
    opDist (rotSU vAxis vAxis_norm s * rotSU (-vAxis.1, -vAxis.2.1, vAxis.2.2) (by nlinarith only [vAxis_norm]) s)
      (rotSU (0, 0, 1) zAxis_norm (2 * vAxis.2.2 * s)) ≤ 10 * s ^ 2 := by
  rw [rotSU, rotSU, quatSU_mul _ _ _ _ (by rw [quatNormSq_mul, rotAxis_normSq vAxis_norm, rotAxis_normSq (by nlinarith only [vAxis_norm]), mul_one])]
  rw [rotSU, opDist_quatSU]
  have hu := vAxis_norm
  have hv1 : |vAxis.1| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith only [hu, sq_nonneg vAxis.2.1, sq_nonneg vAxis.2.2])
  have hv2 : |vAxis.2.1| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith only [hu, sq_nonneg vAxis.1, sq_nonneg vAxis.2.2])
  have huz : vAxis.2.2 ^ 2 ≤ 1 := by nlinarith only [hu, sq_nonneg vAxis.1, sq_nonneg vAxis.2.1]
  have hcs : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith only [Real.cos_sq_add_sin_sq s]
  have hv : vAxis.1 ^ 2 + vAxis.2.1 ^ 2 = 1 - vAxis.2.2 ^ 2 := by linarith only [hu]
  set p := quatMul (rotAxis vAxis s) (rotAxis (-vAxis.1, -vAxis.2.1, vAxis.2.2) s)
  set q := rotAxis (0, 0, 1) (2 * vAxis.2.2 * s)
  have hpw : p.w - q.w = 1 - 2 * Real.sin s ^ 2 * vAxis.2.2 ^ 2 - Real.cos (2 * vAxis.2.2 * s) := by
    have hw' : p.w = Real.cos s ^ 2 + (vAxis.1 ^ 2 + vAxis.2.1 ^ 2 - vAxis.2.2 ^ 2) * Real.sin s ^ 2 := by
      dsimp only [p, quatMul, rotAxis]; ring
    dsimp only [q, rotAxis]; rw [hw', hcs, hv]; ring
  have hpx : p.x - q.x = 2 * Real.sin s ^ 2 * vAxis.2.1 * vAxis.2.2 := by
    dsimp only [p, q, quatMul, rotAxis]; ring
  have hpy : p.y - q.y = -2 * Real.sin s ^ 2 * vAxis.1 * vAxis.2.2 := by
    dsimp only [p, q, quatMul, rotAxis]; ring
  have hpz : p.z - q.z = Real.sin (2 * s) * vAxis.2.2 - Real.sin (2 * vAxis.2.2 * s) := by
    dsimp only [p, q, quatMul, rotAxis]; rw [Real.sin_two_mul s]; ring
  have heq : quatNormSq (quatSub p q) =
      (1 - 2 * Real.sin s ^ 2 * vAxis.2.2 ^ 2 - Real.cos (2 * vAxis.2.2 * s)) ^ 2 +
      (Real.sin (2 * s) * vAxis.2.2 - Real.sin (2 * vAxis.2.2 * s)) ^ 2 +
      (2 * Real.sin s ^ 2 * vAxis.2.1 * vAxis.2.2) ^ 2 +
      (-2 * Real.sin s ^ 2 * vAxis.1 * vAxis.2.2) ^ 2 := by
    dsimp only [quatNormSq, quatSub]; rw [hpw, hpx, hpy, hpz]; ring
  rw [heq]
  exact trotter_quat_bound s vAxis.2.2 vAxis.2.1 vAxis.1 huz hv2 hv1

private lemma trotter_x_step (s : ℝ) :
    opDist (rotSU vAxis vAxis_norm s * rotSU (vAxis.1, -vAxis.2.1, -vAxis.2.2) (by nlinarith only [vAxis_norm]) s)
      (rotSU (1, 0, 0) xAxis_norm (2 * vAxis.1 * s)) ≤ 10 * s ^ 2 := by
  rw [rotSU, rotSU, quatSU_mul _ _ _ _ (by rw [quatNormSq_mul, rotAxis_normSq vAxis_norm, rotAxis_normSq (by nlinarith only [vAxis_norm]), mul_one])]
  rw [rotSU, opDist_quatSU]
  have hu := vAxis_norm
  have hux : vAxis.1 ^ 2 ≤ 1 := by nlinarith only [hu, sq_nonneg vAxis.2.1, sq_nonneg vAxis.2.2]
  have hv2 : |vAxis.2.1| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith only [hu, sq_nonneg vAxis.1, sq_nonneg vAxis.2.2])
  have hv3 : |vAxis.2.2| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.mpr (by nlinarith only [hu, sq_nonneg vAxis.1, sq_nonneg vAxis.2.1])
  have hcs : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith only [Real.cos_sq_add_sin_sq s]
  have hv : vAxis.2.1 ^ 2 + vAxis.2.2 ^ 2 = 1 - vAxis.1 ^ 2 := by linarith only [hu]
  set p := quatMul (rotAxis vAxis s) (rotAxis (vAxis.1, -vAxis.2.1, -vAxis.2.2) s)
  set q := rotAxis (1, 0, 0) (2 * vAxis.1 * s)
  have hpw : p.w - q.w = 1 - 2 * Real.sin s ^ 2 * vAxis.1 ^ 2 - Real.cos (2 * vAxis.1 * s) := by
    have hw' : p.w = Real.cos s ^ 2 + (vAxis.2.1 ^ 2 + vAxis.2.2 ^ 2 - vAxis.1 ^ 2) * Real.sin s ^ 2 := by
      dsimp only [p, quatMul, rotAxis]; ring
    dsimp only [q, rotAxis]; rw [hw', hcs, hv]; ring
  have hpx : p.x - q.x = Real.sin (2 * s) * vAxis.1 - Real.sin (2 * vAxis.1 * s) := by
    dsimp only [p, q, quatMul, rotAxis]; rw [Real.sin_two_mul s]; ring
  have hpy : p.y - q.y = 2 * Real.sin s ^ 2 * vAxis.2.2 * vAxis.1 := by
    dsimp only [p, q, quatMul, rotAxis]; ring
  have hpz : p.z - q.z = -2 * Real.sin s ^ 2 * vAxis.2.1 * vAxis.1 := by
    dsimp only [p, q, quatMul, rotAxis]; ring
  have heq : quatNormSq (quatSub p q) =
      (1 - 2 * Real.sin s ^ 2 * vAxis.1 ^ 2 - Real.cos (2 * vAxis.1 * s)) ^ 2 +
      (Real.sin (2 * s) * vAxis.1 - Real.sin (2 * vAxis.1 * s)) ^ 2 +
      (2 * Real.sin s ^ 2 * vAxis.2.2 * vAxis.1) ^ 2 +
      (-2 * Real.sin s ^ 2 * vAxis.2.1 * vAxis.1) ^ 2 := by
    dsimp only [quatNormSq, quatSub]; rw [hpw, hpx, hpy, hpz]
  rw [heq]
  exact trotter_quat_bound s vAxis.1 vAxis.2.2 vAxis.2.1 hux hv3 hv2

private lemma seqUnitary_flatten_rep (w : List (SU 2)) (m : ℕ) :
    seqUnitary (List.replicate m w).flatten = (seqUnitary w) ^ m := by
  induction m with
  | zero => simp [seqUnitary]
  | succ m _ => simp [seqUnitary, List.replicate_succ, List.flatten_cons, List.prod_append, pow_succ']

private lemma approx_rot_conj (axis : ℝ × ℝ × ℝ) (haxis : axis.1 ^ 2 + axis.2.1 ^ 2 + axis.2.2 ^ 2 = 1)
    (vcomp : ℝ) (hvcomp_ne : vcomp ≠ 0)
    (g g_inv : Fin 6) (hg_inv : gateSU g_inv = (gateSU g)⁻¹)
    (conjAxis : ℝ × ℝ × ℝ) (hconjNorm : conjAxis.1 ^ 2 + conjAxis.2.1 ^ 2 + conjAxis.2.2 ^ 2 = 1)
    (hconj : ∀ s : ℝ, gateSU g * rotSU vAxis vAxis_norm s * (gateSU g)⁻¹ = rotSU conjAxis hconjNorm s)
    (htrot : ∀ s : ℝ, opDist (rotSU vAxis vAxis_norm s * rotSU conjAxis hconjNorm s) (rotSU axis haxis (2 * vcomp * s)) ≤ 10 * s ^ 2)
    (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : List (SU 2), (∀ x ∈ S, x ∈ G) ∧ opDist (rotSU axis haxis θ) (seqUnitary S) < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (10 * θ ^ 2 / (2 * vcomp) ^ 2 / (ε / 2))
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    subst this
    rw [Nat.cast_zero] at hm
    have hnn : 0 ≤ 10 * θ ^ 2 / (2 * vcomp) ^ 2 / (ε / 2) :=
      div_nonneg (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg θ)) (sq_nonneg _)) (half_pos hε).le
    linarith only [hm, hnn]
  obtain ⟨s, hs_def⟩ : ∃ x : ℝ, x = θ / (2 * vcomp * m) := ⟨_, rfl⟩
  have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hstep_le : m * (10 * s ^ 2) < ε / 2 := by
    have hcalc : (m : ℝ) * (10 * s ^ 2) = (10 * θ ^ 2 / (2 * vcomp) ^ 2) / m := by
      rw [hs_def]; field_simp [hvcomp_ne, hm_posR.ne']
    rw [hcalc, div_lt_iff₀ hm_posR]
    have h1 := (div_lt_iff₀ (half_pos hε)).mp hm
    linarith only [h1]
  obtain ⟨k, hk⟩ := dense_vSU s (div_pos (half_pos hε) (mul_pos (by norm_num : (0 : ℝ) < 4) hm_posR))
  let W_step : List (SU 2) :=
    List.replicate (2 * k) (gateSU 4) ++ [gateSU g] ++ List.replicate (2 * k) (gateSU 4) ++ [gateSU g_inv]
  have hW_mem : ∀ x ∈ W_step, x ∈ G := by
    intro x hx
    simp only [W_step, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl <;> exact gateSU_mem_G _
  have hW_unitary : seqUnitary W_step = vSU ^ k * (gateSU g * vSU ^ k * (gateSU g)⁻¹) := by
    simp only [W_step, seqUnitary, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    have hp : (List.replicate (2 * k) (gateSU 4)).prod = vSU ^ k := by
      have h1 := seqUnitary_pow (gateSU 4) (2 * k)
      dsimp only [seqUnitary] at h1
      rw [h1, pow_mul, pow_two, ← vSU_eq]
    rw [hp, hg_inv]
    simp only [mul_assoc]
  let S := (List.replicate m W_step).flatten
  refine ⟨S, ?_, ?_⟩
  · intro x hx
    simp only [S, List.mem_flatten, List.mem_replicate] at hx
    rcases hx with ⟨l, ⟨_, rfl⟩, hxl⟩
    exact hW_mem x hxl
  · rw [show S = (List.replicate m W_step).flatten from rfl, seqUnitary_flatten_rep, hW_unitary]
    obtain ⟨A, hA_def⟩ : ∃ x : SU 2, x = rotSU vAxis vAxis_norm s * (gateSU g * rotSU vAxis vAxis_norm s * (gateSU g)⁻¹) := ⟨_, rfl⟩
    have hA_eq : A = rotSU vAxis vAxis_norm s * rotSU conjAxis hconjNorm s := by
      rw [hA_def, hconj s]
    have hdist_W : opDist A (vSU ^ k * (gateSU g * vSU ^ k * (gateSU g)⁻¹)) < ε / (2 * m) := by
      have h1 := opDist_mul_le (rotSU vAxis vAxis_norm s)
        (gateSU g * rotSU vAxis vAxis_norm s * (gateSU g)⁻¹)
        (vSU ^ k) (gateSU g * vSU ^ k * (gateSU g)⁻¹)
      have h2 := opDist_mul_le (gateSU g * rotSU vAxis vAxis_norm s) ((gateSU g)⁻¹)
        (gateSU g * vSU ^ k) ((gateSU g)⁻¹)
      have h3 := opDist_mul_le (gateSU g) (rotSU vAxis vAxis_norm s) (gateSU g) (vSU ^ k)
      rw [opDist_self, zero_add] at h3
      rw [opDist_self, add_zero] at h2
      calc opDist A (vSU ^ k * (gateSU g * vSU ^ k * (gateSU g)⁻¹))
          ≤ opDist (rotSU vAxis vAxis_norm s) (vSU ^ k) + opDist (rotSU vAxis vAxis_norm s) (vSU ^ k) := by
            rw [hA_def]; linarith only [h1, h2, h3]
        _ < ε / 2 / (4 * (m : ℝ)) + ε / 2 / (4 * (m : ℝ)) := add_lt_add hk hk
        _ = ε / (4 * (m : ℝ)) := by ring
        _ < ε / (2 * (m : ℝ)) := by
            apply div_lt_div_of_pos_left hε (mul_pos (by norm_num) hm_posR) (by linarith only [hm_posR])
    have hpow_W := opDist_pow_le A (vSU ^ k * (gateSU g * vSU ^ k * (gateSU g)⁻¹)) m
    have hpow_W_lt : opDist (A ^ m) ((vSU ^ k * (gateSU g * vSU ^ k * (gateSU g)⁻¹)) ^ m) < ε / 2 := by
      calc opDist (A ^ m) ((vSU ^ k * (gateSU g * vSU ^ k * (gateSU g)⁻¹)) ^ m)
          ≤ m * opDist A (vSU ^ k * (gateSU g * vSU ^ k * (gateSU g)⁻¹)) := hpow_W
        _ < m * (ε / (2 * m)) := mul_lt_mul_of_pos_left hdist_W hm_posR
        _ = ε / 2 := by field_simp [hm_posR.ne']
    have hrot_eq : rotSU axis haxis θ = (rotSU axis haxis (2 * vcomp * s)) ^ m := by
      rw [rotSU_pow]
      congr 1
      rw [hs_def]; field_simp [hvcomp_ne, hm_posR.ne']
    have htrot_m : opDist ((rotSU axis haxis (2 * vcomp * s)) ^ m) (A ^ m) < ε / 2 := by
      have hp := opDist_pow_le (rotSU axis haxis (2 * vcomp * s)) A m
      have hs1 : opDist (rotSU axis haxis (2 * vcomp * s)) A ≤ 10 * s ^ 2 := by
        rw [hA_eq, opDist_symm]
        exact htrot s
      exact (hp.trans (mul_le_mul_of_nonneg_left hs1 hm_posR.le)).trans_lt hstep_le
    rw [hrot_eq]
    exact (opDist_triangle _ (A ^ m) _).trans_lt (by linarith only [hpow_W_lt, htrot_m])

private lemma approx_rotZ (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : List (SU 2), (∀ g ∈ S, g ∈ G) ∧ opDist (rotSU (0, 0, 1) zAxis_norm θ) (seqUnitary S) < ε := by
  have huz_pos : 0 < vAxis.2.2 := by
    dsimp only [vAxis]
    rw [vQuat_eq]
    exact div_pos (by positivity) vR_pos
  have hinv := gateSU_inv_eq 2
  dsimp only at hinv
  exact approx_rot_conj (0, 0, 1) zAxis_norm vAxis.2.2 huz_pos.ne' 2 3 hinv.symm
    (-vAxis.1, -vAxis.2.1, vAxis.2.2) (by nlinarith only [vAxis_norm]) (z_conj_rot vAxis vAxis_norm)
    trotter_z_step θ hε

private lemma approx_rotX (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : List (SU 2), (∀ g ∈ S, g ∈ G) ∧ opDist (rotSU (1, 0, 0) xAxis_norm θ) (seqUnitary S) < ε := by
  have hux_ne : vAxis.1 ≠ 0 := by
    dsimp only [vAxis]
    rw [vQuat_eq]
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    exact div_ne_zero (by linarith only [hs]) vR_pos.ne'
  have hinv := gateSU_inv_eq 0
  dsimp only at hinv
  exact approx_rot_conj (1, 0, 0) xAxis_norm vAxis.1 hux_ne 0 1 hinv.symm
    (vAxis.1, -vAxis.2.1, -vAxis.2.2) (by nlinarith only [vAxis_norm]) (x_conj_rot vAxis vAxis_norm)
    trotter_x_step θ hε

private lemma euler_decomp (U : SU 2) :
    ∃ α β γ : ℝ, U = rotSU (0, 0, 1) zAxis_norm α * rotSU (1, 0, 0) xAxis_norm β *
      rotSU (0, 0, 1) zAxis_norm γ := by
  let q := suToQuat U
  have hq : quatNormSq q = 1 := suToQuat_normSq U
  let a : ℂ := U.1 0 0
  let b : ℂ := U.1 0 1
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have ha : a = (q.w : ℂ) - (q.z : ℂ) * Complex.I := by
      have h := congrFun (congrFun (suToQuat_mat U) 0) 0
      simpa [a, q, quatMat] using h.symm
    have hb : b = -(q.y : ℂ) - (q.x : ℂ) * Complex.I := by
      have h := congrFun (congrFun (suToQuat_mat U) 0) 1
      simpa [b, q, quatMat] using h.symm
    rw [ha, hb, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, Complex.sub_im,
      Complex.mul_im, mul_one, zero_sub, Complex.neg_re, Complex.neg_im, neg_zero]
    unfold quatNormSq at hq
    nlinarith
  have ha_le : ‖a‖ ≤ 1 := by
    rw [← Real.sqrt_sq (norm_nonneg a)]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg ‖b‖])
  let β : ℝ := Real.arccos ‖a‖
  have hcosβ : Real.cos β = ‖a‖ := Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
  have hsinβ : Real.sin β = ‖b‖ := by
    rw [← Real.sqrt_sq (norm_nonneg b)]
    have h1 : ‖b‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith
    rw [h1]
    dsimp [β]
    rw [Real.sin_arccos]
  let φa : ℝ := -Complex.arg a
  let φb : ℝ := -Complex.arg (Complex.I * b)
  let α : ℝ := (φa + φb) / 2
  let γ : ℝ := (φa - φb) / 2
  refine ⟨α, β, γ, ?_⟩
  have hmat : ((rotSU (0, 0, 1) zAxis_norm α * rotSU (1, 0, 0) xAxis_norm β *
      rotSU (0, 0, 1) zAxis_norm γ : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) =
      quatMat (quatMul (quatMul (rotAxis (0, 0, 1) α) (rotAxis (1, 0, 0) β)) (rotAxis (0, 0, 1) γ)) := by
    simp [rotSU, quatSU, quatMat_mul]
  have hsub : suToQuat (rotSU (0, 0, 1) zAxis_norm α * rotSU (1, 0, 0) xAxis_norm β *
      rotSU (0, 0, 1) zAxis_norm γ) = q := by
    have h00 : ((rotSU (0, 0, 1) zAxis_norm α * rotSU (1, 0, 0) xAxis_norm β *
        rotSU (0, 0, 1) zAxis_norm γ : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a := by
      rw [hmat]
      have h1 : (quatMat (quatMul (quatMul (rotAxis (0, 0, 1) α) (rotAxis (1, 0, 0) β))
          (rotAxis (0, 0, 1) γ))) 0 0 =
          Complex.exp ((-(α + γ) : ℝ) * Complex.I) * Real.cos β := by
        simp only [quatMat, quatMul, rotAxis, Matrix.of_apply, Matrix.cons_val_zero,
          mul_zero, mul_one, sub_zero, add_zero, zero_add]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          show -(α + γ) = -α + -γ by ring, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg]
        push_cast
        ring_nf
        simp
        ring
      rw [h1, hcosβ]
      have harg : -(α + γ) = Complex.arg a := by dsimp [α, γ, φa]; ring
      rw [harg, mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I a
    have h01 : ((rotSU (0, 0, 1) zAxis_norm α * rotSU (1, 0, 0) xAxis_norm β *
        rotSU (0, 0, 1) zAxis_norm γ : SU 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = b := by
      rw [hmat]
      have h1 : (quatMat (quatMul (quatMul (rotAxis (0, 0, 1) α) (rotAxis (1, 0, 0) β))
          (rotAxis (0, 0, 1) γ))) 0 1 =
          -Complex.I * Complex.exp ((-(α - γ) : ℝ) * Complex.I) * Real.sin β := by
        simp only [quatMat, quatMul, rotAxis, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          show -(α - γ) = -α + γ by ring, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg]
        push_cast
        ring_nf
        simp
        ring
      rw [h1, hsinβ]
      have harg : -(α - γ) = Complex.arg (Complex.I * b) := by dsimp [α, γ, φb]; ring
      rw [harg]
      have hIb : (‖b‖ : ℂ) * Complex.exp (Complex.arg (Complex.I * b) * Complex.I) = Complex.I * b := by
        have := Complex.norm_mul_exp_arg_mul_I (Complex.I * b)
        simpa [norm_mul, Complex.norm_I, one_mul] using this
      calc -Complex.I * Complex.exp (Complex.arg (Complex.I * b) * Complex.I) * ↑‖b‖
          = -Complex.I * (↑‖b‖ * Complex.exp (Complex.arg (Complex.I * b) * Complex.I)) := by ring
        _ = -Complex.I * (Complex.I * b) := by rw [hIb]
        _ = b := by rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    ext
    · simp only [suToQuat, h00]; rfl
    · simp only [suToQuat, h01]; rfl
    · simp only [suToQuat, h01]; rfl
    · simp only [suToQuat, h00]; rfl
  ext r c
  have h1 := congrFun (congrFun (suToQuat_mat U) r) c
  have h2 := congrFun (congrFun (suToQuat_mat (rotSU (0, 0, 1) zAxis_norm α *
    rotSU (1, 0, 0) xAxis_norm β * rotSU (0, 0, 1) zAxis_norm γ)) r) c
  rw [← h1, ← h2, hsub]

theorem isInstructionSet_G : IsInstructionSet G := by
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩
    rw [gateSU_inv_eq]
    fin_cases i <;> exact gateSU_mem_G _
  · intro U ε hε
    obtain ⟨α, β, γ, rfl⟩ := euler_decomp U
    obtain ⟨S1, hS1, hd1⟩ := approx_rotZ α (div_pos hε (by norm_num : (0 : ℝ) < 3))
    obtain ⟨S2, hS2, hd2⟩ := approx_rotX β (div_pos hε (by norm_num : (0 : ℝ) < 3))
    obtain ⟨S3, hS3, hd3⟩ := approx_rotZ γ (div_pos hε (by norm_num : (0 : ℝ) < 3))
    refine ⟨S1 ++ S2 ++ S3, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact hS1 g hg
      · exact hS2 g hg
      · exact hS3 g hg
    · have hprod : seqUnitary (S1 ++ S2 ++ S3) = seqUnitary S1 * seqUnitary S2 * seqUnitary S3 := by
        simp only [seqUnitary, List.prod_append, mul_assoc]
      rw [hprod]
      have h12 := opDist_mul_le (rotSU (0, 0, 1) zAxis_norm α) (rotSU (1, 0, 0) xAxis_norm β)
        (seqUnitary S1) (seqUnitary S2)
      have h123 := opDist_mul_le (rotSU (0, 0, 1) zAxis_norm α * rotSU (1, 0, 0) xAxis_norm β)
        (rotSU (0, 0, 1) zAxis_norm γ) (seqUnitary S1 * seqUnitary S2) (seqUnitary S3)
      linarith

end GL2QFT_SK_IsInstr_Aux

open Classical
open scoped Matrix
open SKAlgorithm.Qudit

theorem solution
    (G : Finset (SU 2))
    (hinv : ∀ g ∈ G, g⁻¹ ∈ G)
    (hgen : ∀ i : Fin 6, ∃ g ∈ G, (g : Matrix (Fin 2) (Fin 2) ℂ) =
      match i with
      | 0 => !![0, Complex.I; Complex.I, 0]
      | 1 => !![0, -Complex.I; -Complex.I, 0]
      | 2 => !![Complex.I, 0; 0, -Complex.I]
      | 3 => !![-Complex.I, 0; 0, Complex.I]
      | 4 => !![((2 + Real.sqrt 2) / 4 : ℝ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
               -(((Real.sqrt 2 - 2) / 4 : ℝ) : ℂ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I;
               (((Real.sqrt 2 - 2) / 4 : ℝ) : ℂ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
               ((2 + Real.sqrt 2) / 4 : ℝ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I]
      | 5 => !![((2 + Real.sqrt 2) / 4 : ℝ) + ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
               -(((2 - Real.sqrt 2) / 4 : ℝ) : ℂ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I;
               (((2 - Real.sqrt 2) / 4 : ℝ) : ℂ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I,
               ((2 + Real.sqrt 2) / 4 : ℝ) - ((Real.sqrt 2 / 4 : ℝ) : ℂ) * Complex.I]) :
    IsInstructionSet G := by
  have hsub : ∀ i : Fin 6, GL2QFT_SK_IsInstr_Aux.gateSU i ∈ G := by
    intro i
    obtain ⟨g, hgG, hgm⟩ := hgen i
    have hmat_eq : (g : Matrix (Fin 2) (Fin 2) ℂ) =
        (GL2QFT_SK_IsInstr_Aux.gateSU i : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hgm]
      fin_cases i
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [GL2QFT_SK_IsInstr_Aux.gateSU, GL2QFT_SK_IsInstr_Aux.quatSU,
            GL2QFT_SK_IsInstr_Aux.quatMat, GL2QFT_SK_IsInstr_Aux.gateQuat]
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [GL2QFT_SK_IsInstr_Aux.gateSU, GL2QFT_SK_IsInstr_Aux.quatSU,
            GL2QFT_SK_IsInstr_Aux.quatMat, GL2QFT_SK_IsInstr_Aux.gateQuat]
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [GL2QFT_SK_IsInstr_Aux.gateSU, GL2QFT_SK_IsInstr_Aux.quatSU,
            GL2QFT_SK_IsInstr_Aux.quatMat, GL2QFT_SK_IsInstr_Aux.gateQuat]
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [GL2QFT_SK_IsInstr_Aux.gateSU, GL2QFT_SK_IsInstr_Aux.quatSU,
            GL2QFT_SK_IsInstr_Aux.quatMat, GL2QFT_SK_IsInstr_Aux.gateQuat]
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [GL2QFT_SK_IsInstr_Aux.gateSU, GL2QFT_SK_IsInstr_Aux.quatSU,
            GL2QFT_SK_IsInstr_Aux.quatMat, GL2QFT_SK_IsInstr_Aux.gateQuat] <;> ring
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [GL2QFT_SK_IsInstr_Aux.gateSU, GL2QFT_SK_IsInstr_Aux.quatSU,
            GL2QFT_SK_IsInstr_Aux.quatMat, GL2QFT_SK_IsInstr_Aux.gateQuat] <;> ring
    have heq : g = GL2QFT_SK_IsInstr_Aux.gateSU i := Subtype.ext hmat_eq
    rwa [← heq]
  refine ⟨hinv, fun U ε hε => ?_⟩
  obtain ⟨S, hSG, hdist⟩ := GL2QFT_SK_IsInstr_Aux.isInstructionSet_G.2 U ε hε
  refine ⟨S, fun g hg => ?_, hdist⟩
  rcases Finset.mem_image.mp (hSG g hg) with ⟨i, _, rfl⟩
  exact hsub i
