-- Prove2me | solution 1 for GL2QFT.Circuits.sk_u2_approx_decomp
-- status  : ACCEPTED   (prove)
-- author  : @dmitry
-- created : 2026-11-29T17:38:32.416129+00:00
-- url     : https://prove2.me/submissions/336433c2-bab4-4b4f-9577-93be902376a0

import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators
import Definitions.hex_68.hex_d1.Def_SKAlgorithm_Qudit_Model
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime

set_option autoImplicit false

noncomputable section

open Classical
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator BigOperators
open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity SKAlgorithm.Qudit
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OAI.MetricKMedian.Binary.Automatic.Poly
open Polynomial

namespace GL2QFT_SK_U2_Helper

def bEquiv : Fin 2 ≃ Bool where
  toFun i := i == 1
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl

def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun b _ := b
  left_inv b := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def fqEquiv : Fin 2 ≃ Qubits 1 := bEquiv.trans q1Equiv.symm

def toFin2 (M : Matrix (Qubits 1) (Qubits 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.submatrix fqEquiv fqEquiv

def ofFin2 (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  A.submatrix fqEquiv.symm fqEquiv.symm

lemma toFin2_mul (M N : Matrix (Qubits 1) (Qubits 1) ℂ) :
    toFin2 (M * N) = toFin2 M * toFin2 N := by
  ext i j
  simp only [toFin2, Matrix.mul_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv fqEquiv _ _ fun _ => rfl).symm

lemma toFin2_one : toFin2 (1 : Matrix (Qubits 1) (Qubits 1) ℂ) = 1 := by
  ext i j
  simp [toFin2, Matrix.one_apply, fqEquiv.apply_eq_iff_eq]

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

abbrev Q4Z := (ℤ × ℤ) × (ℤ × ℤ)
abbrev QuatZ := Q4Z × ℕ

def quatZOne : QuatZ := (((1, 0), (0, 0)), 1)
def quatZConj (q : QuatZ) : QuatZ := (((q.1.1.1, -q.1.1.2), (-q.1.2.1, -q.1.2.2)), q.2)

def quatZVal (q : QuatZ) : Quat :=
  ⟨(q.1.1.1 : ℝ) / q.2, (q.1.1.2 : ℝ) / q.2, (q.1.2.1 : ℝ) / q.2, (q.1.2.2 : ℝ) / q.2⟩

@[simp] lemma quatZVal_one : quatZVal quatZOne = ⟨1, 0, 0, 0⟩ := by
  simp [quatZVal, quatZOne]

@[simp] lemma quatZVal_conj (q : QuatZ) : quatZVal (quatZConj q) = quatConj (quatZVal q) := by
  ext <;> simp [quatZVal, quatZConj, quatConj] <;> ring


@[fun_prop] theorem int_add : Poly (fun x : ℤ × ℤ => x.1 + x.2) := ⟨PolyProgram.intAdd⟩
@[fun_prop] theorem int_sub : Poly (fun x : ℤ × ℤ => x.1 - x.2) := ⟨PolyProgram.intSub⟩
@[fun_prop] theorem int_mul : Poly (fun x : ℤ × ℤ => x.1 * x.2) := ⟨PolyProgram.intMul⟩
@[fun_prop] theorem int_neg : Poly (fun x : ℤ => -x) := ⟨PolyProgram.intNeg⟩
@[fun_prop] theorem int_abs : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
@[fun_prop] theorem int_ofNat : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
@[fun_prop] theorem int_lt : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := ⟨PolyProgram.intLT⟩
@[fun_prop] theorem int_eq : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := ⟨PolyProgram.intEQ⟩
@[fun_prop] theorem int_lt_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp int_lt (Poly.pair hf hg)
@[fun_prop] theorem int_le_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (int_lt_comp hg hf)
@[fun_prop] theorem int_eq_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp int_eq (Poly.pair hf hg)
@[fun_prop] theorem nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem nat_asList_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩

lemma enc_pair_len {α β : Type} [Coding α] [Coding β] (a : α) (b : β) :
    (enc (a, b)).length = 2 * (enc a).length + 1 + (enc b).length :=
  encodePair_length enc enc (a, b)

lemma enc_bool_len (b : Bool) : (enc b).length = 1 := rfl

lemma enc_nat_len (n : ℕ) : (enc n).length = n.bits.length := rfl

lemma enc_int_len (z : ℤ) : (enc z).length = 3 + z.natAbs.bits.length :=
  Signed.encode_length z

/-! ### sqrtNat -/

def sqrtStep (st : ℕ × (ℕ × ℕ)) (_ : Bool) : ℕ × (ℕ × ℕ) :=
  if st.2.1 + 1 < st.2.2 then
    let mid := (st.2.1 + st.2.2) / 2
    if mid * mid ≤ st.1 then (st.1, (mid, st.2.2)) else (st.1, (st.2.1, mid))
  else st

@[fun_prop] theorem sqrtStep_poly :
    Poly (fun x : (ℕ × (ℕ × ℕ)) × Bool => sqrtStep x.1 x.2) := by
  unfold sqrtStep
  fun_prop

noncomputable def sqrtFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (ℕ × ℕ))))
      (enc (α := ℕ × (ℕ × ℕ)))
      (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) := by
  refine PolyProgram.listFold sqrtStep_poly.program false (10 * X + 20) (fun as st pre suf _ => ?_)
  have hinv : ∀ (ls : List Bool) (s : ℕ × (ℕ × ℕ)),
      (ls.foldl sqrtStep s).1 = s.1 ∧
      (ls.foldl sqrtStep s).2.1 ≤ max s.2.1 s.2.2 ∧
      (ls.foldl sqrtStep s).2.2 ≤ max s.2.1 s.2.2 := by
    intro ls
    induction ls with
    | nil => intro s; simp
    | cons b ls ih =>
        intro s
        simp only [List.foldl_cons]
        have hstep : (sqrtStep s b).1 = s.1 ∧
            (sqrtStep s b).2.1 ≤ max s.2.1 s.2.2 ∧
            (sqrtStep s b).2.2 ≤ max s.2.1 s.2.2 := by
          dsimp only [sqrtStep]
          split_ifs with h1 h2
          · exact ⟨rfl, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _), le_max_right _ _⟩
          · exact ⟨rfl, le_max_left _ _, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _)⟩
          · exact ⟨rfl, le_max_left _ _, le_max_right _ _⟩
        have hrec := ih (sqrtStep s b)
        refine ⟨hrec.1.trans hstep.1, hrec.2.1.trans (max_le hstep.2.1 hstep.2.2),
          hrec.2.2.trans (max_le hstep.2.1 hstep.2.2)⟩
  rcases st with ⟨k, ⟨lo, hi⟩⟩
  obtain ⟨h1, h2, h3⟩ := hinv pre (k, (lo, hi))
  dsimp only at h1 h2 h3
  change (enc (pre.foldl sqrtStep (k, (lo, hi)))).length ≤
    (10 * X + 20).eval (enc (as, (k, (lo, hi)))).length
  have henc_st : ∀ s : ℕ × (ℕ × ℕ),
      (enc s).length = 2 * s.1.bits.length + 1 + (2 * s.2.1.bits.length + 1 + s.2.2.bits.length) := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  have hm1 := NatBinary.length_mono h2
  have hm2 := NatBinary.length_mono h3
  have hmmax : (max lo hi).bits.length ≤ lo.bits.length + hi.bits.length := by
    rcases le_total lo hi with h | h <;> simp [h]
  rw [henc_st (pre.foldl sqrtStep (k, (lo, hi))), enc_pair_len, henc_st (k, (lo, hi)), h1]
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  omega

@[fun_prop] theorem sqrtFold_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) :=
  ⟨sqrtFoldProg⟩

@[fun_prop] theorem sqrtFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (ℕ × ℕ)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl sqrtStep (init x)) :=
  Poly.comp sqrtFold_poly (Poly.pair hxs hinit)

def sqrtNat (K : ℕ) : ℕ :=
  ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1

@[fun_prop] theorem sqrtNat_poly : Poly sqrtNat := by
  unfold sqrtNat; fun_prop

lemma sqrtNat_eq (K : ℕ) : sqrtNat K = Nat.sqrt K := by
  have hinv : ∀ (ls : List Bool) (lo hi : ℕ),
      lo ^ 2 ≤ K → K < hi ^ 2 → lo < hi →
      let res := ls.foldl sqrtStep (K, (lo, hi))
      res.1 = K ∧ res.2.1 ^ 2 ≤ K ∧ K < res.2.2 ^ 2 ∧ res.2.1 < res.2.2 ∧
        res.2.2 - res.2.1 - 1 ≤ (hi - lo - 1) / 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro lo hi h1 h2 h3; simp [h1, h2, h3]
    | cons b ls ih =>
        intro lo hi h1 h2 h3
        simp only [List.foldl_cons, List.length_cons]
        by_cases hgap : lo + 1 < hi
        · set mid := (lo + hi) / 2
          have hlo_lt_mid : lo < mid := by omega
          have hmid_lt_hi : mid < hi := by omega
          by_cases hsq : mid * mid ≤ K
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (mid, hi)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih mid hi (by simpa [sq] using hsq) h2 hmid_lt_hi
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, mid)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            have hmid_gt : K < mid ^ 2 := by rw [sq]; omega
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo mid h1 hmid_gt hlo_lt_mid
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
        · have heq : hi = lo + 1 := by omega
          have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, hi)) := by simp [sqrtStep, hgap]
          rw [hs]
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo hi h1 h2 h3
          refine ⟨r1, r2, r3, r4, ?_⟩
          have : hi - lo - 1 = 0 := by omega
          rw [this, Nat.zero_div] at r5 ⊢
          exact r5
  obtain ⟨_, h1, h2, h3, h4⟩ := hinv (true :: K.bits) 0 (K + 1) (by simp) (by nlinarith) (by omega)
  simp only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel] at h4
  have hpow : K < 2 ^ (K.size + 1) := (Nat.lt_size_self K).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hzero : K / 2 ^ (K.bits.length + 1) = 0 :=
    Nat.div_eq_of_lt (by simpa only [Nat.size_eq_bits_len] using hpow)
  rw [hzero] at h4
  have hgap : ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.2 =
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1 := by omega
  rw [Nat.eq_sqrt]
  change ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 *
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 ≤ K ∧
    K < (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1) *
      (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1)
  refine ⟨by simpa only [sq] using h1, ?_⟩
  rw [← hgap]
  simpa only [sq] using h2

/-! ### Additional Poly @[fun_prop] helpers & List utilities -/

@[fun_prop] theorem nat_add : Poly (fun x : ℕ × ℕ => x.1 + x.2) := ⟨PolyProgram.natAdd⟩
@[fun_prop] theorem nat_sub : Poly (fun x : ℕ × ℕ => x.1 - x.2) := ⟨PolyProgram.natSub⟩
@[fun_prop] theorem nat_mul : Poly (fun x : ℕ × ℕ => x.1 * x.2) := ⟨PolyProgram.natMul⟩
@[fun_prop] theorem nat_lt : Poly (fun x : ℕ × ℕ => decide (x.1 < x.2)) := ⟨PolyProgram.natLT⟩
@[fun_prop] theorem nat_eq : Poly (fun x : ℕ × ℕ => decide (x.1 = x.2)) := ⟨PolyProgram.natEQ⟩

@[fun_prop] theorem nat_lt_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp nat_lt (Poly.pair hf hg)

@[fun_prop] theorem nat_le_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (nat_lt_comp hg hf)

@[fun_prop] theorem nat_eq_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp nat_eq (Poly.pair hf hg)

@[fun_prop] theorem list_cons {α : Type} [Coding α] :
    Poly (fun x : α × List α => x.1 :: x.2) := ⟨PolyProgram.listCons enc⟩

@[fun_prop] theorem list_headD {α : Type} [Coding α] [Inhabited α] :
    Poly (fun xs : List α => xs.head?.getD default) := ⟨PolyProgram.listHead enc default⟩

@[fun_prop] theorem list_isEmpty {α : Type} [Coding α] :
    Poly (fun xs : List α => xs.isEmpty) := ⟨PolyProgram.listIsEmpty enc⟩

@[fun_prop] theorem bool_and : Poly (fun x : Bool × Bool => x.1 && x.2) := ⟨PolyProgram.boolAnd⟩
@[fun_prop] theorem bool_or : Poly (fun x : Bool × Bool => x.1 || x.2) := ⟨PolyProgram.boolOr⟩

@[fun_prop] theorem list_cons_comp {α β : Type} [Coding α] [Coding β] {a : α → β} {xs : α → List β}
    (ha : Poly a) (hxs : Poly xs) : Poly (fun x => a x :: xs x) :=
  Poly.comp list_cons (Poly.pair ha hxs)

@[fun_prop] theorem list_take_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).take (n x)) :=
  Poly.comp list_take (Poly.pair hxs hn)

@[fun_prop] theorem list_drop_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} {n : α → ℕ} (hxs : Poly xs) (hn : Poly n) :
    Poly (fun x => (xs x).drop (n x)) :=
  Poly.comp list_drop (Poly.pair hxs hn)

@[fun_prop] theorem list_reverse_comp {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {xs : α → List β} (hxs : Poly xs) :
    Poly (fun x => (xs x).reverse) :=
  Poly.comp list_reverse hxs

@[fun_prop] theorem nat_add_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp nat_add (Poly.pair hf hg)

@[fun_prop] theorem nat_sub_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := Poly.comp nat_sub (Poly.pair hf hg)

@[fun_prop] theorem nat_mul_comp {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp nat_mul (Poly.pair hf hg)


abbrev Q4ZP := (ℤ × ℤ) × (ℤ × ℤ)
abbrev QuatZP := Q4ZP × ℕ

def quatZOneP : QuatZP := (((1, 0), (0, 0)), 1)

def approxWNum (ap : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) : ℤ × ℤ × ℕ :=
  let a00 := ap.1.1; let a01 := ap.1.2; let a10 := ap.2.1; let a11 := ap.2.2
  let d_re := a00.1 * a11.1 - a00.2 * a11.2 - (a01.1 * a10.1 - a01.2 * a10.2)
  let d_im := a00.1 * a11.2 + a00.2 * a11.1 - (a01.1 * a10.2 + a01.2 * a10.1)
  let R1 : ℤ := (sqrtNat (d_re.natAbs * d_re.natAbs + d_im.natAbs * d_im.natAbs) : ℤ)
  let hx := if 0 ≤ d_re then R1 + d_re else d_im
  let hy := if 0 ≤ d_re then d_im else R1 - d_re
  let Rw : ℤ := (sqrtNat ((hx * hx + hy * hy).natAbs) : ℤ)
  let px := if 0 ≤ hx then Rw + hx else hy
  let py := if 0 ≤ hx then hy else Rw - hx
  let Dw0 := px * px + py * py
  if Dw0 ≤ 0 then (1, (0, 1)) else (px * px - py * py, (2 * px * py, Dw0.natAbs))

@[fun_prop] theorem approxWNum_poly : Poly approxWNum := by unfold approxWNum; fun_prop

def approxM0Vec (w : ℤ × ℤ × ℕ) (ap : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let cw := w.1; let sw := w.2.1
  let a00 := ap.1.1; let a01 := ap.1.2; let a10 := ap.2.1; let a11 := ap.2.2
  let m00r := cw * a00.1 + sw * a00.2; let m00i := cw * a00.2 - sw * a00.1
  let m01r := cw * a01.1 + sw * a01.2; let m01i := cw * a01.2 - sw * a01.1
  let m10r := cw * a10.1 + sw * a10.2; let m10i := cw * a10.2 - sw * a10.1
  let m11r := cw * a11.1 + sw * a11.2; let m11i := cw * a11.2 - sw * a11.1
  ((m00r + m11r, -(m01i + m10i)), (m10r - m01r, m11i - m00i))

@[fun_prop] theorem approxM0Vec_poly :
    Poly (fun x : (ℤ × ℤ × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) => approxM0Vec x.1 x.2) := by
  unfold approxM0Vec; fun_prop

def approxProj3 (v : (ℤ × ℤ) × (ℤ × ℤ)) : QuatZP :=
  let mw0 := v.1.1; let mx0 := v.1.2; let my0 := v.2.1; let mz0 := v.2.2
  let sgn : ℤ := if mw0 < 0 then -1 else 1
  let mw := sgn * mw0; let mx := sgn * mx0; let my := sgn * my0; let mz := sgn * mz0
  let R4 : ℤ := (sqrtNat (mw.natAbs * mw.natAbs + mx.natAbs * mx.natAbs +
    my.natAbs * my.natAbs + mz.natAbs * mz.natAbs) : ℤ)
  let u0 := R4 + mw
  let v2 := mx * mx + my * my + mz * mz
  let D4 := u0 * u0 + v2
  if D4 ≤ 0 then quatZOneP
  else (((sgn * (u0 * u0 - v2), sgn * (2 * u0 * mx)), (sgn * (2 * u0 * my), sgn * (2 * u0 * mz))), D4.natAbs)

@[fun_prop] theorem approxProj3_poly : Poly approxProj3 := by unfold approxProj3; fun_prop

def approxU0Num (w : ℤ × ℤ × ℕ) (ap : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) : QuatZP :=
  approxProj3 (approxM0Vec w ap)

@[fun_prop] theorem approxU0Num_poly :
    Poly (fun x : (ℤ × ℤ × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) => approxU0Num x.1 x.2) := by
  unfold approxU0Num; fun_prop

def approxToSu2PairP (ap : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) : QuatZP × QuatZP :=
  let w := approxWNum ap
  let qPhase : QuatZP := (((w.1, 0), (0, -w.2.1)), w.2.2)
  (qPhase, approxU0Num w ap)

@[fun_prop] theorem approxToSu2PairP_poly : Poly approxToSu2PairP := by
  unfold approxToSu2PairP; fun_prop

@[fun_prop] theorem approxToSu2PairP_poly_comp {α : Type} [Coding α]
    {f : α → ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))} (hf : Poly f) :
    Poly (fun x => approxToSu2PairP (f x)) := Poly.comp approxToSu2PairP_poly hf

def quatZBitsOk (x : ℕ × QuatZP) : Bool :=
  let lim := x.1; let q := x.2
  decide (q.1.1.1.natAbs.bits.length ≤ lim) &&
  decide (q.1.1.2.natAbs.bits.length ≤ lim) &&
  decide (q.1.2.1.natAbs.bits.length ≤ lim) &&
  decide (q.1.2.2.natAbs.bits.length ≤ lim) &&
  decide (q.2.bits.length ≤ lim)

@[fun_prop] theorem quatZBitsOk_poly : Poly quatZBitsOk := by unfold quatZBitsOk; fun_prop

abbrev U2ApproxP := ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))

lemma bits_len_le_of_lt (m K : ℕ) (h : m < 2 ^ K) : m.bits.length ≤ K := by
  have : m.size ≤ K := Nat.size_le.mpr h
  rw [← Nat.size_eq_bits_len] at this
  exact this


private lemma dyadicC_eq (B : ℕ) (a : ℤ × ℤ) :
    dyadicC B a = (((a.1 : ℝ) / 2 ^ B : ℝ) : ℂ) + (((a.2 : ℝ) / 2 ^ B : ℝ) : ℂ) * Complex.I := by
  unfold dyadicC; push_cast; ring

lemma dyadicC_re (B : ℕ) (a : ℤ × ℤ) : (dyadicC B a).re = (a.1 : ℝ) / 2 ^ B := by
  rw [dyadicC_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma dyadicC_im (B : ℕ) (a : ℤ × ℤ) : (dyadicC B a).im = (a.2 : ℝ) / 2 ^ B := by
  rw [dyadicC_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma unitary_row_norm_sq (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ) (r : Qubits 1) :
    ‖U r (fun _ => false)‖ ^ 2 + ‖U r (fun _ => true)‖ ^ 2 = 1 := by
  have hm : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hrr := congrFun (congrFun hm r) r
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hrr
  have hsum : (∑ c : Qubits 1, U r c * star (U r c)) =
      U r (fun _ => true) * star (U r (fun _ => true)) +
      U r (fun _ => false) * star (U r (fun _ => false)) := by
    have h1 : (∑ b : Bool, U r (q1Equiv.symm b) * star (U r (q1Equiv.symm b))) =
        ∑ c : Qubits 1, U r c * star (U r c) :=
      Equiv.sum_comp q1Equiv.symm (fun c => U r c * star (U r c))
    rw [← h1, Fintype.sum_bool]
    rfl
  rw [hsum] at hrr
  have hre := congrArg Complex.re hrr
  have hz : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [Complex.add_re, Complex.one_re, hz] at hre
  linarith

lemma unitary_entry_norm_le_one (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ) (i j : Qubits 1) : ‖U i j‖ ≤ 1 := by
  have hr := unitary_row_norm_sq U hU i
  have hj : j = (fun _ => false) ∨ j = (fun _ => true) := by
    cases h : q1Equiv j
    · left; ext a; fin_cases a; exact h
    · right; ext a; fin_cases a; exact h
  have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
    rcases hj with rfl | rfl <;> nlinarith [norm_nonneg (U i (fun _ => false)), norm_nonneg (U i (fun _ => true))]
  nlinarith [norm_nonneg (U i j)]

private lemma natAbs_le_of_dyadic_err {zℂ : ℂ} {B : ℕ} {a : ℤ × ℤ}
    (hz : ‖zℂ‖ ≤ 1) (herr : ‖zℂ - dyadicC B a‖ ≤ (1 / 2 : ℝ) ^ B) :
    a.1.natAbs ≤ 2 ^ B + 1 ∧ a.2.natAbs ≤ 2 ^ B + 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have hre_err : |zℂ.re - (a.1 : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B := by
    rw [← dyadicC_re B a, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans herr
  have him_err : |zℂ.im - (a.2 : ℝ) / 2 ^ B| ≤ (1 / 2 : ℝ) ^ B := by
    rw [← dyadicC_im B a, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans herr
  have hre_le : |zℂ.re| ≤ 1 := (Complex.abs_re_le_norm zℂ).trans hz
  have him_le : |zℂ.im| ≤ 1 := (Complex.abs_im_le_norm zℂ).trans hz
  have ha1 : |(a.1 : ℝ)| ≤ (2 : ℝ) ^ B + 1 := by
    have hdiv : |(a.1 : ℝ)| / (2 : ℝ) ^ B ≤ 1 + (1 / 2 : ℝ) ^ B := by
      rw [← abs_of_pos hpow_pos, ← abs_div]
      have htri := abs_sub_le ((a.1 : ℝ) / 2 ^ B) zℂ.re 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      linarith [abs_le.mp hre_err, abs_le.mp hre_le]
    have hmul := mul_le_mul_of_nonneg_right hdiv hpow_pos.le
    rw [div_mul_cancel₀ _ hpow_pos.ne', add_mul, one_mul, one_div, inv_pow,
      inv_mul_cancel₀ hpow_pos.ne'] at hmul
    exact hmul
  have ha2 : |(a.2 : ℝ)| ≤ (2 : ℝ) ^ B + 1 := by
    have hdiv : |(a.2 : ℝ)| / (2 : ℝ) ^ B ≤ 1 + (1 / 2 : ℝ) ^ B := by
      rw [← abs_of_pos hpow_pos, ← abs_div]
      have htri := abs_sub_le ((a.2 : ℝ) / 2 ^ B) zℂ.im 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      linarith [abs_le.mp him_err, abs_le.mp him_le]
    have hmul := mul_le_mul_of_nonneg_right hdiv hpow_pos.le
    rw [div_mul_cancel₀ _ hpow_pos.ne', add_mul, one_mul, one_div, inv_pow,
      inv_mul_cancel₀ hpow_pos.ne'] at hmul
    exact hmul
  have hn1 : (a.1.natAbs : ℝ) ≤ ((2 ^ B + 1 : ℕ) : ℝ) := by
    push_cast; simpa [← Int.cast_abs] using ha1
  have hn2 : (a.2.natAbs : ℝ) ≤ ((2 ^ B + 1 : ℕ) : ℝ) := by
    push_cast; simpa [← Int.cast_abs] using ha2
  exact ⟨by exact_mod_cast hn1, by exact_mod_cast hn2⟩



/-! ### 4.3 ApproxToSu2PairP SU(2) Decomposition & Bitlength Bounds -/

private lemma nat_sqrt_le_of_le_sq {N K : ℕ} (h : N ≤ K * K) : Nat.sqrt N ≤ K := by
  exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by nlinarith))

private lemma nat_sqrt_ge_of_sq_le {N K : ℕ} (h : K * K ≤ N) : K ≤ Nat.sqrt N := by
  by_contra hlt
  have h1 : Nat.sqrt N < K := by omega
  have h2 : N < K ^ 2 := Nat.sqrt_lt'.mp h1
  rw [sq] at h2
  omega

private lemma natAbs_sq_cast_real (z : ℤ) : (z.natAbs : ℝ) * (z.natAbs : ℝ) = (z : ℝ) * (z : ℝ) := by
  have h : ((z.natAbs * z.natAbs : ℕ) : ℤ) = z * z := by
    rw [← Int.natAbs_mul, Int.natAbs_of_nonneg (mul_self_nonneg z)]
  have h2 : (((z.natAbs * z.natAbs : ℕ) : ℤ) : ℝ) = ((z * z : ℤ) : ℝ) := congrArg Int.cast h
  rw [Int.cast_natCast, Nat.cast_mul, Int.cast_mul] at h2; exact h2

private lemma two_pow_le_sqrt_of_real {m N : ℕ} (h : ((2 : ℝ) ^ m) ^ 2 ≤ (N : ℝ)) :
    2 ^ m ≤ Nat.sqrt N := by
  have hcast : ((2 ^ m * 2 ^ m : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; rw [← sq]; exact h
  exact nat_sqrt_ge_of_sq_le (by exact_mod_cast hcast)

private lemma int_sqrt_ge_two_pow_real {m N : ℕ} (h : 2 ^ m ≤ Nat.sqrt N) :
    (2 : ℝ) ^ m ≤ ((Nat.sqrt N : ℤ) : ℝ) := by
  have hr : ((2 ^ m : ℕ) : ℝ) ≤ ((Nat.sqrt N : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at hr; exact hr

private lemma quat_coords_abs_le_one (q : Quat) (hq : quatNormSq q = 1) :
    |q.w| ≤ 1 ∧ |q.x| ≤ 1 ∧ |q.y| ≤ 1 ∧ |q.z| ≤ 1 := by
  have hnn : 0 ≤ q.w ^ 2 ∧ 0 ≤ q.x ^ 2 ∧ 0 ≤ q.y ^ 2 ∧ 0 ≤ q.z ^ 2 :=
    ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, sq_nonneg _⟩
  dsimp [quatNormSq] at hq
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hb : (0 : ℝ) ≤ 1 := by norm_num
  have hw : q.w ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith only [hq, h1, hnn.2.1, hnn.2.2.1, hnn.2.2.2]
  have hx : q.x ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith only [hq, h1, hnn.1, hnn.2.2.1, hnn.2.2.2]
  have hy : q.y ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith only [hq, h1, hnn.1, hnn.2.1, hnn.2.2.2]
  have hz : q.z ^ 2 ≤ (1 : ℝ) ^ 2 := by linarith only [hq, h1, hnn.1, hnn.2.1, hnn.2.2.1]
  exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hw hb), abs_le.mpr (abs_le_of_sq_le_sq' hx hb),
    abs_le.mpr (abs_le_of_sq_le_sq' hy hb), abs_le.mpr (abs_le_of_sq_le_sq' hz hb)⟩

private lemma quatMat_sub_entry_bound (q1 q2 : Quat) (e : ℝ)
    (hw : |q1.w - q2.w| ≤ e) (hx : |q1.x - q2.x| ≤ e)
    (hy : |q1.y - q2.y| ≤ e) (hz : |q1.z - q2.z| ≤ e)
    (i j : Fin 2) :
    ‖quatMat q1 i j - quatMat q2 i j‖ ≤ 2 * e := by
  rw [← Matrix.sub_apply, ← quatMat_sub]
  have h2 : ∀ a1 a2 : ℝ, |a1| ≤ e → |a2| ≤ e → ‖(a1 : ℂ) + (a2 : ℂ) * Complex.I‖ ≤ 2 * e := by
    intro a1 a2 h1 h2
    calc ‖(a1 : ℂ) + (a2 : ℂ) * Complex.I‖ ≤ ‖(a1 : ℂ)‖ + ‖(a2 : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |a1| + |a2| := by simp [Complex.norm_real]
      _ ≤ 2 * e := by linarith
  fin_cases i <;> fin_cases j <;>
    simp only [quatMat, quatSub, Matrix.of_apply]
  · rw [show ((q1.w - q2.w : ℝ) : ℂ) - ((q1.z - q2.z : ℝ) : ℂ) * Complex.I =
        ((q1.w - q2.w : ℝ) : ℂ) + ((-(q1.z - q2.z) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact h2 _ _ hw (by rw [abs_neg]; exact hz)
  · rw [show -((q1.y - q2.y : ℝ) : ℂ) - ((q1.x - q2.x : ℝ) : ℂ) * Complex.I =
        ((-(q1.y - q2.y) : ℝ) : ℂ) + ((-(q1.x - q2.x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact h2 _ _ (by rw [abs_neg]; exact hy) (by rw [abs_neg]; exact hx)
  · rw [show ((q1.y - q2.y : ℝ) : ℂ) - ((q1.x - q2.x : ℝ) : ℂ) * Complex.I =
        ((q1.y - q2.y : ℝ) : ℂ) + ((-(q1.x - q2.x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact h2 _ _ hy (by rw [abs_neg]; exact hx)
  · exact h2 _ _ hw hz

private lemma vec4_unit_norm_err (vw vx vy vz qw qx qy qz e : ℝ) (he : 0 ≤ e)
    (hq : qw ^ 2 + qx ^ 2 + qy ^ 2 + qz ^ 2 = 1)
    (hw : |vw - qw| ≤ e) (hx : |vx - qx| ≤ e) (hy : |vy - qy| ≤ e) (hz : |vz - qz| ≤ e) :
    |Real.sqrt (vw ^ 2 + vx ^ 2 + vy ^ 2 + vz ^ 2) - 1| ≤ 2 * e := by
  set r := Real.sqrt (vw ^ 2 + vx ^ 2 + vy ^ 2 + vz ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = vw ^ 2 + vx ^ 2 + vy ^ 2 + vz ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcs : (vw * qw + vx * qx + vy * qy + vz * qz) ^ 2 ≤ r ^ 2 := by
    have hid : r ^ 2 * 1 - (vw * qw + vx * qx + vy * qy + vz * qz) ^ 2 =
        (vw * qx - vx * qw) ^ 2 + (vw * qy - vy * qw) ^ 2 + (vw * qz - vz * qw) ^ 2 +
        (vx * qy - vy * qx) ^ 2 + (vx * qz - vz * qx) ^ 2 + (vy * qz - vz * qy) ^ 2 := by
      rw [hr_sq, ← hq]; ring
    linarith [hid, sq_nonneg (vw * qx - vx * qw), sq_nonneg (vw * qy - vy * qw),
      sq_nonneg (vw * qz - vz * qw), sq_nonneg (vx * qy - vy * qx),
      sq_nonneg (vx * qz - vz * qx), sq_nonneg (vy * qz - vz * qy)]
  have hdot : vw * qw + vx * qx + vy * qy + vz * qz ≤ r :=
    (abs_le_of_sq_le_sq' hcs hr_nonneg).2
  have h1 := sq_le_sq' (abs_le.mp hw).1 (abs_le.mp hw).2
  have h2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have h3 := sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2
  have h4 := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have hsum_d : (vw - qw) ^ 2 + (vx - qx) ^ 2 + (vy - qy) ^ 2 + (vz - qz) ^ 2 ≤ (2 * e) ^ 2 := by
    linarith [h1, h2, h3, h4]
  have hid2 : (vw - qw) ^ 2 + (vx - qx) ^ 2 + (vy - qy) ^ 2 + (vz - qz) ^ 2 =
      r ^ 2 + 1 - 2 * (vw * qw + vx * qx + vy * qy + vz * qz) := by
    rw [hr_sq, ← hq]; ring
  have hdiff_sq : (r - 1) ^ 2 ≤ (2 * e) ^ 2 := by
    have hsq_eq : (r - 1) ^ 2 = r ^ 2 + 1 - 2 * r := by ring
    linarith [hsq_eq, hid2, hsum_d, hdot]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hdiff_sq (by linarith only [he]))

private lemma two_pow_5B18_sq (B : ℕ) :
    16 * (2 ^ (5 * B + 18) * 2 ^ (5 * B + 18)) = 2 ^ (10 * B + 40) := by
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_add]
  congr 1; omega

private lemma int_sqrt_sq_le_real (N : ℕ) : ((Nat.sqrt N : ℤ) : ℝ) ^ 2 ≤ (N : ℝ) := by
  have h : ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le N
  simpa [sq] using h

private lemma real_le_int_sqrt_succ_sq (N : ℕ) : (N : ℝ) ≤ (((Nat.sqrt N : ℤ) : ℝ) + 1) ^ 2 := by
  have h : (N : ℝ) < (((Nat.sqrt N + 1) * (Nat.sqrt N + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_succ_sqrt N
  have h1 : (((Nat.sqrt N + 1) * (Nat.sqrt N + 1) : ℕ) : ℝ) = (((Nat.sqrt N : ℤ) : ℝ) + 1) ^ 2 := by
    push_cast; ring
  linarith [h, h1]

private lemma step_diff_bound {R r a b c K : ℝ} (hR_pos : 0 < R) (_hK : 0 ≤ K)
    (ha : |a| ≤ 2 * R) (hb : |b| ≤ 3 * R) (hc : |c| ≤ K * R)
    (hr1 : |r - R| ≤ 1) (hr2 : |r ^ 2 - R ^ 2| ≤ 3 * R) :
    |2 * a * b * (r - R) - (r ^ 2 - R ^ 2) * c| ≤ (12 + 3 * K) * R ^ 2 := by
  have hR0 : 0 ≤ R := hR_pos.le
  have hab : 2 * |a| * |b| ≤ 12 * R ^ 2 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2))
      hb (abs_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR0))
    linarith only [h1]
  have h1 : |2 * a * b * (r - R)| ≤ 12 * R ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul hab hr1 (abs_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (sq_nonneg R))).trans_eq (mul_one _)
  have h2 : |(r ^ 2 - R ^ 2) * c| ≤ 3 * K * R ^ 2 := by
    rw [abs_mul]
    have hp := mul_le_mul hr2 hc (abs_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hR0)
    linarith only [hp]
  exact (abs_sub _ _).trans (by linarith only [h1, h2])

private lemma halfAngle_step_spec (x y R : ℝ) (hR : 1 ≤ R)
    (hlo : R ^ 2 ≤ x ^ 2 + y ^ 2) (hhi : x ^ 2 + y ^ 2 ≤ (R + 1) ^ 2) :
    let hx := if 0 ≤ x then R + x else y
    let hy := if 0 ≤ x then y else R - x
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    let d := hx ^ 2 + hy ^ 2
    R ≤ r ∧ r ≤ R + 1 ∧ 2 * R ^ 2 ≤ d ∧
    ‖((((hx ^ 2 - hy ^ 2 : ℝ) : ℂ) + ((2 * hx * hy : ℝ) : ℂ) * Complex.I) / (d : ℂ)) -
      (((x : ℂ) + (y : ℂ) * Complex.I) / (r : ℂ))‖ ≤ 21 / R := by
  dsimp only
  set hx := if 0 ≤ x then R + x else y
  set hy := if 0 ≤ x then y else R - x
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  set d := hx ^ 2 + hy ^ 2
  have hR_pos : 0 < R := by linarith only [hR]
  have hr_ge : R ≤ r := by
    rw [← Real.sqrt_sq hR_pos.le]
    exact Real.sqrt_le_sqrt hlo
  have hr_le : r ≤ R + 1 := by
    rw [← Real.sqrt_sq (by linarith only [hR] : 0 ≤ R + 1)]
    exact Real.sqrt_le_sqrt hhi
  have hr_pos : 0 < r := by linarith only [hR_pos, hr_ge]
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hd_ge : 2 * R ^ 2 ≤ d := by
    by_cases hpos : 0 ≤ x
    · dsimp only [hx, hy, d]; simp only [hpos, ↓reduceIte]; nlinarith only [hlo, hR, hpos]
    · dsimp only [hx, hy, d]; simp only [hpos, ↓reduceIte]; nlinarith only [hlo, hR, not_le.mp hpos]
  have hd_pos : 0 < d := by nlinarith only [hR_pos, hd_ge]
  have hr_le_2R : r ≤ 2 * R := by linarith only [hR, hr_le]
  have hx_le_r : |x| ≤ r := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only [hr_sq, sq_nonneg y]) hr_pos.le)
  have hy_le_r : |y| ≤ r := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only [hr_sq, sq_nonneg x]) hr_pos.le)
  have hx_le : |x| ≤ 2 * R := hx_le_r.trans hr_le_2R
  have hy_le : |y| ≤ 2 * R := hy_le_r.trans hr_le_2R
  have hrR_le : |r - R| ≤ 1 := abs_le.mpr ⟨by linarith only [hr_ge], by linarith only [hr_le]⟩
  have hrR2_le : |r ^ 2 - R ^ 2| ≤ 3 * R := abs_le.mpr ⟨by nlinarith only [hr_ge, hr_le, hR], by nlinarith only [hr_ge, hr_le, hR]⟩
  have hdr : 2 * R ^ 3 ≤ d * r := by nlinarith only [hR_pos, hr_ge, hd_ge]
  have hy2 : y ^ 2 = r ^ 2 - x ^ 2 := by linarith only [hr_sq]
  have ⟨hnum_re, hnum_im⟩ :
      |(hx ^ 2 - hy ^ 2) * r - d * x| ≤ 24 * R ^ 2 ∧ |2 * hx * hy * r - d * y| ≤ 18 * R ^ 2 := by
    by_cases hpos : 0 ≤ x
    · have hid_re : (hx ^ 2 - hy ^ 2) * r - d * x =
          2 * x * (R + x) * (r - R) - (r ^ 2 - R ^ 2) * (r + x) := by
        dsimp only [hx, hy, d]; simp only [hpos, ↓reduceIte]; rw [hy2]; ring
      have hid_im : 2 * hx * hy * r - d * y =
          2 * y * (R + x) * (r - R) - (r ^ 2 - R ^ 2) * y := by
        dsimp only [hx, hy, d]; simp only [hpos, ↓reduceIte]; rw [hy2]; ring
      have hRx : |R + x| ≤ 3 * R := abs_le.mpr ⟨by linarith only [hR, hpos], by linarith only [hR, (abs_le.mp hx_le).2]⟩
      have hrx : |r + x| ≤ 4 * R := abs_le.mpr ⟨by linarith only [hr_ge, hR, (abs_le.mp hx_le).1], by linarith only [hr_le_2R, (abs_le.mp hx_le).2]⟩
      refine ⟨?_, ?_⟩
      · rw [hid_re]
        exact (step_diff_bound hR_pos (by norm_num : (0 : ℝ) ≤ 4) hx_le hRx hrx hrR_le hrR2_le).trans_eq (by ring)
      · rw [hid_im]
        exact (step_diff_bound hR_pos (by norm_num : (0 : ℝ) ≤ 2) hy_le hRx hy_le hrR_le hrR2_le).trans_eq (by ring)
    · have hid_re : (hx ^ 2 - hy ^ 2) * r - d * x =
          2 * x * (R - x) * (r - R) - (r ^ 2 - R ^ 2) * (-(r - x)) := by
        dsimp only [hx, hy, d]; simp only [hpos, ↓reduceIte]; rw [hy2]; ring
      have hid_im : 2 * hx * hy * r - d * y =
          2 * y * (R - x) * (r - R) - (r ^ 2 - R ^ 2) * y := by
        dsimp only [hx, hy, d]; simp only [hpos, ↓reduceIte]; rw [hy2]; ring
      have hRx : |R - x| ≤ 3 * R := abs_le.mpr ⟨by linarith only [hR, (abs_le.mp hx_le).2], by linarith only [hR, (abs_le.mp hx_le).1]⟩
      have hrx : |-(r - x)| ≤ 4 * R := by
        rw [abs_neg]; exact abs_le.mpr ⟨by linarith only [hr_ge, hR, (abs_le.mp hx_le).2], by linarith only [hr_le_2R, (abs_le.mp hx_le).1]⟩
      refine ⟨?_, ?_⟩
      · rw [hid_re]
        exact (step_diff_bound hR_pos (by norm_num : (0 : ℝ) ≤ 4) hx_le hRx hrx hrR_le hrR2_le).trans_eq (by ring)
      · rw [hid_im]
        exact (step_diff_bound hR_pos (by norm_num : (0 : ℝ) ≤ 2) hy_le hRx hy_le hrR_le hrR2_le).trans_eq (by ring)
  set z1 : ℝ := (hx ^ 2 - hy ^ 2) / d - x / r
  set z2 : ℝ := (2 * hx * hy) / d - y / r
  have h2R3_pos : 0 < 2 * R ^ 3 := mul_pos (by norm_num) (pow_pos hR_pos 3)
  have hz1 : |z1| ≤ 12 / R := by
    have hz : z1 = ((hx ^ 2 - hy ^ 2) * r - d * x) / (d * r) := by
      dsimp only [z1]; field_simp [hd_pos.ne', hr_pos.ne']
    rw [hz, abs_div, abs_of_pos (mul_pos hd_pos hr_pos)]
    have hdiv := div_le_div₀ (mul_nonneg (by norm_num) (sq_nonneg R)) hnum_re h2R3_pos hdr
    exact hdiv.trans_eq (by field_simp [hR_pos.ne']; ring)
  have hz2 : |z2| ≤ 9 / R := by
    have hz : z2 = (2 * hx * hy * r - d * y) / (d * r) := by
      dsimp only [z2]; field_simp [hd_pos.ne', hr_pos.ne']
    rw [hz, abs_div, abs_of_pos (mul_pos hd_pos hr_pos)]
    have hdiv := div_le_div₀ (mul_nonneg (by norm_num) (sq_nonneg R)) hnum_im h2R3_pos hdr
    exact hdiv.trans_eq (by field_simp [hR_pos.ne']; ring)
  have hdiff : ((((hx ^ 2 - hy ^ 2 : ℝ) : ℂ) + ((2 * hx * hy : ℝ) : ℂ) * Complex.I) / (d : ℂ)) -
      (((x : ℂ) + (y : ℂ) * Complex.I) / (r : ℂ)) = (z1 : ℂ) + (z2 : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.div_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_ofReal]
      dsimp only [z1]; field_simp [hd_pos.ne', hr_pos.ne']; ring
    · simp only [Complex.sub_im, Complex.add_im, Complex.div_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_ofReal]
      dsimp only [z2]; field_simp [hd_pos.ne', hr_pos.ne']; ring
  refine ⟨hr_ge, hr_le, hd_ge, ?_⟩
  rw [hdiff]
  have htri : ‖(z1 : ℂ) + (z2 : ℂ) * Complex.I‖ ≤ |z1| + |z2| := by
    have h1 := norm_add_le (z1 : ℂ) ((z2 : ℂ) * Complex.I)
    have h2 : ‖(z1 : ℂ)‖ + ‖(z2 : ℂ) * Complex.I‖ = |z1| + |z2| := by simp [Complex.norm_real]
    exact h1.trans_eq h2
  exact htri.trans ((add_le_add hz1 hz2).trans_eq (by ring))

private lemma proj4_step_spec (mw mx my mz R : ℝ)
    (hmw : 0 ≤ mw) (hR : 1 ≤ R)
    (hlo : R ^ 2 ≤ mw ^ 2 + mx ^ 2 + my ^ 2 + mz ^ 2)
    (hhi : mw ^ 2 + mx ^ 2 + my ^ 2 + mz ^ 2 ≤ (R + 1) ^ 2) :
    let r := Real.sqrt (mw ^ 2 + mx ^ 2 + my ^ 2 + mz ^ 2)
    let u0 := R + mw
    let v2 := mx ^ 2 + my ^ 2 + mz ^ 2
    let D := u0 ^ 2 + v2
    R ≤ r ∧ r ≤ R + 1 ∧ 2 * R ^ 2 ≤ D ∧
    |(u0 ^ 2 - v2) / D - mw / r| ≤ 12 / R ∧
    |(2 * u0 * mx) / D - mx / r| ≤ 9 / R ∧
    |(2 * u0 * my) / D - my / r| ≤ 9 / R ∧
    |(2 * u0 * mz) / D - mz / r| ≤ 9 / R := by
  dsimp only
  set r := Real.sqrt (mw ^ 2 + mx ^ 2 + my ^ 2 + mz ^ 2)
  set u0 := R + mw
  set v2 := mx ^ 2 + my ^ 2 + mz ^ 2
  set D := u0 ^ 2 + v2
  have hR_pos : 0 < R := by linarith only [hR]
  have h2R3_pos : 0 < 2 * R ^ 3 := mul_pos (by norm_num) (pow_pos hR_pos 3)
  have hr_ge : R ≤ r := by
    rw [← Real.sqrt_sq hR_pos.le]; exact Real.sqrt_le_sqrt hlo
  have hr_le : r ≤ R + 1 := by
    rw [← Real.sqrt_sq (by linarith only [hR] : 0 ≤ R + 1)]; exact Real.sqrt_le_sqrt hhi
  have hr_pos : 0 < r := by linarith only [hR_pos, hr_ge]
  have hr_sq : r ^ 2 = mw ^ 2 + v2 := by
    dsimp only [r, v2]; rw [Real.sq_sqrt (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))]; ring
  have hv2 : v2 = r ^ 2 - mw ^ 2 := by linarith only [hr_sq]
  have hD_ge : 2 * R ^ 2 ≤ D := by
    dsimp only [D, u0, v2]; nlinarith only [hlo, hmw, hR]
  have hD_pos : 0 < D := by nlinarith only [hR_pos, hD_ge]
  have hdr : 2 * R ^ 3 ≤ D * r := by nlinarith only [hR_pos, hr_ge, hD_ge]
  have hr_le_2R : r ≤ 2 * R := by linarith only [hR, hr_le]
  have hmw_le_r : mw ≤ r := by
    have : mw ^ 2 ≤ r ^ 2 := by nlinarith only [hr_sq, sq_nonneg mx, sq_nonneg my, sq_nonneg mz]
    have := abs_le_of_sq_le_sq' this hr_pos.le
    exact this.2
  have hmw_le : mw ≤ 2 * R := hmw_le_r.trans hr_le_2R
  have hmw_abs : |mw| ≤ 2 * R := by rw [abs_of_nonneg hmw]; exact hmw_le
  have hRm : |R + mw| ≤ 3 * R := by rw [abs_of_pos (by linarith only [hR_pos, hmw])]; linarith only [hR, hmw_le]
  have hrm : |r + mw| ≤ 4 * R := by rw [abs_of_pos (by linarith only [hr_pos, hmw])]; linarith only [hr_le_2R, hmw_le]
  have hrR_le : |r - R| ≤ 1 := abs_le.mpr ⟨by linarith only [hr_ge], by linarith only [hr_le]⟩
  have hrR2_le : |r ^ 2 - R ^ 2| ≤ 3 * R := abs_le.mpr ⟨by nlinarith only [hr_ge, hr_le, hR], by nlinarith only [hr_ge, hr_le, hR]⟩
  have hnum0 : |(u0 ^ 2 - v2) * r - D * mw| ≤ 24 * R ^ 2 := by
    have hid : (u0 ^ 2 - v2) * r - D * mw =
        2 * mw * (R + mw) * (r - R) - (r ^ 2 - R ^ 2) * (r + mw) := by
      dsimp only [u0, D]; rw [hv2]; ring
    rw [hid]
    exact (step_diff_bound hR_pos (by norm_num : (0 : ℝ) ≤ 4) hmw_abs hRm hrm hrR_le hrR2_le).trans_eq (by ring)
  have herr0 : |(u0 ^ 2 - v2) / D - mw / r| ≤ 12 / R := by
    have hz : (u0 ^ 2 - v2) / D - mw / r = ((u0 ^ 2 - v2) * r - D * mw) / (D * r) := by
      field_simp [hD_pos.ne', hr_pos.ne']
    rw [hz, abs_div, abs_of_pos (mul_pos hD_pos hr_pos)]
    exact (div_le_div₀ (mul_nonneg (by norm_num) (sq_nonneg R)) hnum0 h2R3_pos hdr).trans_eq
      (by field_simp [hR_pos.ne']; ring)
  have herr_t : ∀ t : ℝ, t ^ 2 ≤ v2 → |(2 * u0 * t) / D - t / r| ≤ 9 / R := by
    intro t ht2
    have htr : |t| ≤ r := abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only [ht2, hr_sq, sq_nonneg mw]) hr_pos.le)
    have ht2R : |t| ≤ 2 * R := htr.trans hr_le_2R
    have hnum_t : |(2 * u0 * t) * r - D * t| ≤ 18 * R ^ 2 := by
      have hid : 2 * u0 * t * r - D * t =
          2 * t * (R + mw) * (r - R) - (r ^ 2 - R ^ 2) * t := by
        dsimp only [u0, D]; rw [hv2]; ring
      rw [hid]
      exact (step_diff_bound hR_pos (by norm_num : (0 : ℝ) ≤ 2) ht2R hRm ht2R hrR_le hrR2_le).trans_eq (by ring)
    have hz : (2 * u0 * t) / D - t / r = ((2 * u0 * t) * r - D * t) / (D * r) := by
      field_simp [hD_pos.ne', hr_pos.ne']
    rw [hz, abs_div, abs_of_pos (mul_pos hD_pos hr_pos)]
    exact (div_le_div₀ (mul_nonneg (by norm_num) (sq_nonneg R)) hnum_t h2R3_pos hdr).trans_eq
      (by field_simp [hR_pos.ne']; ring)
  refine ⟨hr_ge, hr_le, hD_ge, herr0, ?_, ?_, ?_⟩
  · exact herr_t mx (by dsimp only [v2]; linarith only [sq_nonneg my, sq_nonneg mz])
  · exact herr_t my (by dsimp only [v2]; linarith only [sq_nonneg mx, sq_nonneg mz])
  · exact herr_t mz (by dsimp only [v2]; linarith only [sq_nonneg mx, sq_nonneg my])

private lemma approxProj3_val_spec (mw0 mx0 my0 mz0 : ℤ) (B M4 : ℕ)
    (hB : 10 ≤ B)
    (hM4_pow : 16 * (M4 * M4) ≤ 2 ^ (10 * B + 40))
    (hb : mw0.natAbs ≤ M4 ∧ mx0.natAbs ≤ M4 ∧ my0.natAbs ≤ M4 ∧ mz0.natAbs ≤ M4)
    (denom : ℝ) (hd_pos : 0 < denom)
    (hr4_ge_pow : (2 : ℝ) ^ (5 * B - 5) ≤ denom)
    (hr4_eq : Real.sqrt ((mw0 : ℝ) ^ 2 + (mx0 : ℝ) ^ 2 + (my0 : ℝ) ^ 2 + (mz0 : ℝ) ^ 2) = denom) :
    let qU0 := approxProj3 ((mw0, mx0), (my0, mz0))
    0 < qU0.2 ∧ quatNormSq (quatZVal qU0) = 1 ∧ quatZBitsOk (10 * B + 41, qU0) = true ∧
    |(quatZVal qU0).w - (mw0 : ℝ) / denom| ≤ 12 / (2 : ℝ) ^ (5 * B - 6) ∧
    |(quatZVal qU0).x - (mx0 : ℝ) / denom| ≤ 12 / (2 : ℝ) ^ (5 * B - 6) ∧
    |(quatZVal qU0).y - (my0 : ℝ) / denom| ≤ 12 / (2 : ℝ) ^ (5 * B - 6) ∧
    |(quatZVal qU0).z - (mz0 : ℝ) / denom| ≤ 12 / (2 : ℝ) ^ (5 * B - 6) := by
  dsimp only
  set sgn : ℤ := if mw0 < 0 then -1 else 1
  set mw : ℤ := sgn * mw0; set mx : ℤ := sgn * mx0; set my : ℤ := sgn * my0; set mz : ℤ := sgn * mz0
  set N4 : ℕ := mw.natAbs * mw.natAbs + mx.natAbs * mx.natAbs + my.natAbs * my.natAbs + mz.natAbs * mz.natAbs
  set R4 : ℤ := (sqrtNat N4 : ℤ)
  set u0 : ℤ := R4 + mw
  set v2 : ℤ := mx * mx + my * my + mz * mz
  set D4 : ℤ := u0 * u0 + v2
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> decide
  have hsgn_abs : sgn.natAbs = 1 := by dsimp [sgn]; split_ifs <;> decide
  have hsgn_r : (sgn : ℝ) * (sgn : ℝ) = 1 := by exact_mod_cast hsgn_sq
  have hsgn_abs_r : |(sgn : ℝ)| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hmw_nonneg : 0 ≤ (mw : ℝ) := by
    dsimp [mw, sgn]; split_ifs with h
    · have : (mw0 : ℝ) < 0 := by exact_mod_cast h
      push_cast; linarith only [this]
    · have : 0 ≤ (mw0 : ℝ) := by exact_mod_cast (by omega : 0 ≤ mw0)
      push_cast; linarith only [this]
  have hN4_eq : (N4 : ℝ) = (mw : ℝ) ^ 2 + (mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2 := by
    dsimp [N4]; push_cast
    rw [natAbs_sq_cast_real, natAbs_sq_cast_real, natAbs_sq_cast_real, natAbs_sq_cast_real]; ring
  have hsum_m : (mw : ℝ) ^ 2 + (mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2 =
      (mw0 : ℝ) ^ 2 + (mx0 : ℝ) ^ 2 + (my0 : ℝ) ^ 2 + (mz0 : ℝ) ^ 2 := by
    have hs2 : (sgn : ℝ) ^ 2 = 1 := by rw [sq]; exact hsgn_r
    dsimp [mw, mx, my, mz]; push_cast
    calc ((sgn : ℝ) * mw0) ^ 2 + ((sgn : ℝ) * mx0) ^ 2 + ((sgn : ℝ) * my0) ^ 2 + ((sgn : ℝ) * mz0) ^ 2
        = (sgn : ℝ) ^ 2 * ((mw0 : ℝ) ^ 2 + mx0 ^ 2 + my0 ^ 2 + mz0 ^ 2) := by ring
      _ = _ := by rw [hs2, one_mul]
  have hr4_m : Real.sqrt ((mw : ℝ) ^ 2 + (mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2) = denom := by
    rw [hsum_m, hr4_eq]
  have hR4_eq : R4 = (Nat.sqrt N4 : ℤ) := by dsimp [R4]; rw [sqrtNat_eq]
  have hR4_sq : (R4 : ℝ) ^ 2 ≤ (mw : ℝ) ^ 2 + (mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2 := by
    rw [← hN4_eq, hR4_eq]; exact int_sqrt_sq_le_real N4
  have hR4_hi : (mw : ℝ) ^ 2 + (mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2 ≤ ((R4 : ℝ) + 1) ^ 2 := by
    rw [← hN4_eq, hR4_eq]; exact real_le_int_sqrt_succ_sq N4
  have hR4_ge_pow : (2 : ℝ) ^ (5 * B - 6) ≤ (R4 : ℝ) := by
    have h1 : (2 : ℝ) ^ (5 * B - 6) ≤ denom :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans hr4_ge_pow
    have h2 := mul_self_le_mul_self (pow_nonneg (by norm_num) _) h1
    rw [← sq, ← hr4_m, Real.mul_self_sqrt (add_nonneg (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)),
      ← hN4_eq] at h2
    rw [hR4_eq]
    exact int_sqrt_ge_two_pow_real (two_pow_le_sqrt_of_real h2)
  have hR4_ge_1 : (1 : ℝ) ≤ (R4 : ℝ) := (one_le_pow₀ (by norm_num)).trans hR4_ge_pow
  have hproj := proj4_step_spec (mw : ℝ) (mx : ℝ) (my : ℝ) (mz : ℝ) (R4 : ℝ) hmw_nonneg hR4_ge_1 hR4_sq hR4_hi
  dsimp only at hproj
  obtain ⟨_, _, hD4_ge, hp_w, hp_x, hp_y, hp_z⟩ := hproj
  have hD4_pos : 0 < D4 := by
    have hR4_z : 1 ≤ R4 := by exact_mod_cast hR4_ge_1
    have hmw_z : 0 ≤ mw := by exact_mod_cast hmw_nonneg
    have hu0_z : 1 ≤ u0 := by dsimp [u0]; omega
    have hu02_z : 0 < u0 * u0 := mul_pos hu0_z hu0_z
    have hv2_z : 0 ≤ v2 :=
      add_nonneg (add_nonneg (mul_self_nonneg mx) (mul_self_nonneg my)) (mul_self_nonneg mz)
    dsimp [D4]; omega
  have hqU0_eq : approxProj3 ((mw0, mx0), (my0, mz0)) =
      (((sgn * (u0 * u0 - v2), sgn * (2 * u0 * mx)),
        (sgn * (2 * u0 * my), sgn * (2 * u0 * mz))), D4.natAbs) := by
    change (if D4 ≤ 0 then quatZOneP else (((sgn * (u0 * u0 - v2), sgn * (2 * u0 * mx)),
      (sgn * (2 * u0 * my), sgn * (2 * u0 * mz))), D4.natAbs)) = _
    rw [if_neg (by omega)]
  have hqU0_D : 0 < (approxProj3 ((mw0, mx0), (my0, mz0))).2 := by
    rw [hqU0_eq]; dsimp; exact Int.natAbs_pos.mpr hD4_pos.ne'
  have hD4_cast : (D4.natAbs : ℝ) = (D4 : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hD4_pos.le]
  have hqU0_norm : quatNormSq (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))) = 1 := by
    rw [hqU0_eq]
    dsimp [quatZVal, quatNormSq]
    rw [hD4_cast]
    have hdne : (D4 : ℝ) ≠ 0 := by exact_mod_cast hD4_pos.ne'
    field_simp [hdne]
    have hs2 : (sgn : ℝ) ^ 2 = 1 := by rw [sq]; exact hsgn_r
    push_cast
    calc ((sgn : ℝ) * ((u0 : ℝ) * u0 - v2)) ^ 2 + ((sgn : ℝ) * (2 * u0 * mx)) ^ 2 +
          ((sgn : ℝ) * (2 * u0 * my)) ^ 2 + ((sgn : ℝ) * (2 * u0 * mz)) ^ 2
        = (sgn : ℝ) ^ 2 * (((u0 : ℝ) ^ 2 - v2) ^ 2 + (2 * u0 * mx) ^ 2 +
            (2 * u0 * my) ^ 2 + (2 * u0 * mz) ^ 2) := by ring
      _ = 1 * (((u0 : ℝ) ^ 2 + v2) ^ 2) := by rw [hs2]; dsimp [v2]; push_cast; ring
      _ = (D4 : ℝ) ^ 2 := by dsimp [D4]; push_cast; ring
  have hmw_b : mw.natAbs ≤ M4 := by dsimp [mw]; rw [Int.natAbs_mul, hsgn_abs, one_mul]; exact hb.1
  have hmx_b : mx.natAbs ≤ M4 := by dsimp [mx]; rw [Int.natAbs_mul, hsgn_abs, one_mul]; exact hb.2.1
  have hmy_b : my.natAbs ≤ M4 := by dsimp [my]; rw [Int.natAbs_mul, hsgn_abs, one_mul]; exact hb.2.2.1
  have hmz_b : mz.natAbs ≤ M4 := by dsimp [mz]; rw [Int.natAbs_mul, hsgn_abs, one_mul]; exact hb.2.2.2
  have hR4_b : R4.natAbs ≤ 2 * M4 := by
    rw [hR4_eq, Int.natAbs_natCast]
    apply nat_sqrt_le_of_le_sq
    have p1 := Nat.mul_le_mul hmw_b hmw_b
    have p2 := Nat.mul_le_mul hmx_b hmx_b
    have p3 := Nat.mul_le_mul hmy_b hmy_b
    have p4 := Nat.mul_le_mul hmz_b hmz_b
    have h4x : ∀ x : ℕ, x * x + x * x + x * x + x * x = 2 * x * (2 * x) := fun x => by ring
    exact ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p1 p2) p3) p4).trans_eq (h4x M4))
  have hu0_b : u0.natAbs ≤ 3 * M4 :=
    (Int.natAbs_add_le R4 mw).trans
      ((Nat.add_le_add hR4_b hmw_b).trans_eq ((show ∀ x : ℕ, 2 * x + x = 3 * x from fun x => by ring) M4))
  have hv2_b : v2.natAbs ≤ 3 * (M4 * M4) := by
    dsimp only [v2]
    have h1 := Int.natAbs_add_le (mx * mx + my * my) (mz * mz)
    have h2 := Int.natAbs_add_le (mx * mx) (my * my)
    simp only [Int.natAbs_mul] at h1 h2
    have p2 := Nat.mul_le_mul hmx_b hmx_b
    have p3 := Nat.mul_le_mul hmy_b hmy_b
    have p4 := Nat.mul_le_mul hmz_b hmz_b
    have h3x : ∀ x : ℕ, x * x + x * x + x * x = 3 * (x * x) := fun x => by ring
    exact h1.trans ((Nat.add_le_add (h2.trans (Nat.add_le_add p2 p3)) p4).trans_eq (h3x M4))
  have hu02_b : (u0 * u0).natAbs ≤ 9 * (M4 * M4) := by
    rw [Int.natAbs_mul]
    have h9x : ∀ x : ℕ, 3 * x * (3 * x) = 9 * (x * x) := fun x => by ring
    exact (Nat.mul_le_mul hu0_b hu0_b).trans_eq (h9x M4)
  have h_le_bits : ∀ n : ℕ, n ≤ 2 ^ (10 * B + 40) → n.bits.length ≤ 10 * B + 41 := by
    intro n hn
    have hlt : n < 2 ^ (10 * B + 41) := by
      have hpow : 2 ^ (10 * B + 40) < 2 ^ (10 * B + 41) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      exact hn.trans_lt hpow
    exact bits_len_le_of_lt n (10 * B + 41) hlt
  have h12_le_16 : ∀ x : ℕ, 9 * (x * x) + 3 * (x * x) ≤ 16 * (x * x) := fun x => by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right (x * x) (by decide)
  have hq0_b : (u0 * u0 - v2).natAbs ≤ 2 ^ (10 * B + 40) :=
    (Int.natAbs_sub_le (u0 * u0) v2).trans ((Nat.add_le_add hu02_b hv2_b).trans ((h12_le_16 M4).trans hM4_pow))
  have hq_t_b : ∀ t : ℤ, t.natAbs ≤ M4 → (2 * u0 * t).natAbs ≤ 2 ^ (10 * B + 40) := by
    intro t ht
    have h1 : (2 * u0 * t).natAbs = 2 * (u0.natAbs * t.natAbs) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, mul_assoc]; rfl
    have h6_le_16 : ∀ x : ℕ, 2 * (3 * x * x) ≤ 16 * (x * x) := fun x => by
      have h6 : 2 * (3 * x * x) = 6 * (x * x) := by ring
      rw [h6]; exact Nat.mul_le_mul_right (x * x) (by decide)
    rw [h1]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hu0_b ht)).trans ((h6_le_16 M4).trans hM4_pow)
  have hD4_b : D4.natAbs ≤ 2 ^ (10 * B + 40) :=
    (Int.natAbs_add_le (u0 * u0) v2).trans ((Nat.add_le_add hu02_b hv2_b).trans ((h12_le_16 M4).trans hM4_pow))
  have hqU0_bits : quatZBitsOk (10 * B + 41, approxProj3 ((mw0, mx0), (my0, mz0))) = true := by
    rw [hqU0_eq]
    have hsgn_mul : ∀ x : ℤ, (sgn * x).natAbs = x.natAbs := fun x => by
      rw [Int.natAbs_mul, hsgn_abs, one_mul]
    simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq, hsgn_mul]
    exact ⟨⟨⟨⟨h_le_bits _ hq0_b, h_le_bits _ (hq_t_b mx hmx_b)⟩,
      h_le_bits _ (hq_t_b my hmy_b)⟩, h_le_bits _ (hq_t_b mz hmz_b)⟩, h_le_bits _ hD4_b⟩
  have hR4_inv_le : 12 / (R4 : ℝ) ≤ 12 / (2 : ℝ) ^ (5 * B - 6) :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos (by norm_num) _) hR4_ge_pow
  have hR4_inv9 : 9 / (R4 : ℝ) ≤ 12 / (2 : ℝ) ^ (5 * B - 6) :=
    (div_le_div_of_nonneg_right (by norm_num) (by linarith only [hR4_ge_1] : (0 : ℝ) ≤ (R4 : ℝ))).trans hR4_inv_le
  have hcomp : ∀ (num t0 t : ℤ), t = sgn * t0 →
      |(num : ℝ) / (D4 : ℝ) - (t : ℝ) / denom| ≤ 12 / (2 : ℝ) ^ (5 * B - 6) →
      |((sgn * num : ℤ) : ℝ) / (D4.natAbs : ℝ) - (t0 : ℝ) / denom| ≤ 12 / (2 : ℝ) ^ (5 * B - 6) := by
    intro num t0 t ht herr
    rw [hD4_cast]
    have hid : ((sgn * num : ℤ) : ℝ) / (D4 : ℝ) - (t0 : ℝ) / denom =
        (sgn : ℝ) * ((num : ℝ) / (D4 : ℝ) - (t : ℝ) / denom) := by
      have ht_r : (sgn : ℝ) * (t : ℝ) = (t0 : ℝ) := by
        have htr : (t : ℝ) = (sgn : ℝ) * (t0 : ℝ) := by exact_mod_cast ht
        rw [htr, ← mul_assoc, hsgn_r, one_mul]
      rw [← ht_r]; push_cast; field_simp [hD4_pos.ne', hd_pos.ne']
    rw [hid, abs_mul, hsgn_abs_r, one_mul]; exact herr
  refine ⟨hqU0_D, hqU0_norm, hqU0_bits, ?_, ?_, ?_, ?_⟩
  · have hval : (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).w =
        ((sgn * (u0 * u0 - v2) : ℤ) : ℝ) / (D4.natAbs : ℝ) := by rw [hqU0_eq]; rfl
    rw [hval]
    apply hcomp (u0 * u0 - v2) mw0 mw rfl
    have hpush : ((u0 * u0 - v2 : ℤ) : ℝ) / (D4 : ℝ) =
        (((R4 : ℝ) + (mw : ℝ)) ^ 2 - ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2)) /
          (((R4 : ℝ) + (mw : ℝ)) ^ 2 + ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2)) := by
      dsimp [D4, u0, v2]; push_cast; ring
    rw [hpush, ← hr4_m]; exact hp_w.trans hR4_inv_le
  · have hval : (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).x =
        ((sgn * (2 * u0 * mx) : ℤ) : ℝ) / (D4.natAbs : ℝ) := by rw [hqU0_eq]; rfl
    rw [hval]
    apply hcomp (2 * u0 * mx) mx0 mx rfl
    have hpush : ((2 * u0 * mx : ℤ) : ℝ) / (D4 : ℝ) =
        (2 * ((R4 : ℝ) + (mw : ℝ)) * (mx : ℝ)) /
          (((R4 : ℝ) + (mw : ℝ)) ^ 2 + ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2)) := by
      dsimp [D4, u0, v2]; push_cast; ring
    rw [hpush, ← hr4_m]; exact hp_x.trans hR4_inv9
  · have hval : (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).y =
        ((sgn * (2 * u0 * my) : ℤ) : ℝ) / (D4.natAbs : ℝ) := by rw [hqU0_eq]; rfl
    rw [hval]
    apply hcomp (2 * u0 * my) my0 my rfl
    have hpush : ((2 * u0 * my : ℤ) : ℝ) / (D4 : ℝ) =
        (2 * ((R4 : ℝ) + (mw : ℝ)) * (my : ℝ)) /
          (((R4 : ℝ) + (mw : ℝ)) ^ 2 + ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2)) := by
      dsimp [D4, u0, v2]; push_cast; ring
    rw [hpush, ← hr4_m]; exact hp_y.trans hR4_inv9
  · have hval : (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).z =
        ((sgn * (2 * u0 * mz) : ℤ) : ℝ) / (D4.natAbs : ℝ) := by rw [hqU0_eq]; rfl
    rw [hval]
    apply hcomp (2 * u0 * mz) mz0 mz rfl
    have hpush : ((2 * u0 * mz : ℤ) : ℝ) / (D4 : ℝ) =
        (2 * ((R4 : ℝ) + (mw : ℝ)) * (mz : ℝ)) /
          (((R4 : ℝ) + (mw : ℝ)) ^ 2 + ((mx : ℝ) ^ 2 + (my : ℝ) ^ 2 + (mz : ℝ) ^ 2)) := by
      dsimp [D4, u0, v2]; push_cast; ring
    rw [hpush, ← hr4_m]; exact hp_z.trans hR4_inv9

private lemma toFin2_conjTranspose (M : Matrix (Qubits 1) (Qubits 1) ℂ) :
    toFin2 (Mᴴ) = (toFin2 M)ᴴ := by
  ext i j; rfl

private lemma toFin2_mem_unitary {U : Matrix (Qubits 1) (Qubits 1) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ) :
    toFin2 U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  change toFin2 U * (toFin2 U)ᴴ = 1
  change U * Uᴴ = 1 at hU
  rw [← toFin2_conjTranspose, ← toFin2_mul, hU, toFin2_one]

private lemma unitary_fin2_det_norm {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) : ‖M.det‖ = 1 := by
  have hm : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  have hdet := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  have hnorm : ‖M.det‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hdet
    have hmul : (M.det * star M.det).re = ‖M.det‖ ^ 2 := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hmul, Complex.one_re] at hre
    exact hre
  nlinarith [norm_nonneg M.det]

private lemma unitary_two_by_two_su_approx {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let U_su : Matrix (Fin 2) (Fin 2) ℂ :=
      !![M 0 0, M 0 1; -star (M 0 1), star (M 0 0)]
    U_su ∈ SU 2 ∧ ∀ i j : Fin 2, ‖M i j - U_su i j‖ ≤ ‖M.det - 1‖ := by
  dsimp only
  set U_su : Matrix (Fin 2) (Fin 2) ℂ :=
    !![M 0 0, M 0 1; -star (M 0 1), star (M 0 0)]
  have hm : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  have hm00 := congrFun (congrFun hm 0) 0
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hm00
  have hrow0 : M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) = 1 := hm00
  have hnorm00 : ‖M 0 0‖ ≤ 1 := by
    have hre := congrArg Complex.re hrow0
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at hre
    have hsq : ‖M 0 0‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith only [hre, sq_nonneg (M 0 1).re, sq_nonneg (M 0 1).im]
    nlinarith only [hsq, norm_nonneg (M 0 0)]
  have hnorm01 : ‖M 0 1‖ ≤ 1 := by
    have hre := congrArg Complex.re hrow0
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at hre
    have hsq : ‖M 0 1‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith only [hre, sq_nonneg (M 0 0).re, sq_nonneg (M 0 0).im]
    nlinarith only [hsq, norm_nonneg (M 0 1)]
  have hsu : U_su ∈ SU 2 := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j; revert i j
      rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
        simp only [U_su, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply,
          Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]
      · exact hrow0
      · ring
      · ring
      · linear_combination hrow0
    · simp only [U_su, Matrix.det_fin_two_of]
      calc M 0 0 * star (M 0 0) - M 0 1 * (-star (M 0 1))
          = M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) := by ring
        _ = 1 := hrow0
  let adj : Matrix (Fin 2) (Fin 2) ℂ := !![M 1 1, -M 0 1; -M 1 0, M 0 0]
  have hadj_mul : adj * M = M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; revert i j
    rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
      simp only [adj, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two] <;> ring
  have hadj_eq : adj = M.det • Mᴴ := by
    calc adj = adj * (1 : Matrix (Fin 2) (Fin 2) ℂ) := (Matrix.mul_one adj).symm
      _ = adj * (M * Mᴴ) := by rw [hm]
      _ = (adj * M) * Mᴴ := (Matrix.mul_assoc adj M Mᴴ).symm
      _ = (M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Mᴴ := by rw [hadj_mul]
      _ = M.det • Mᴴ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h11_id : M 1 1 = M.det * star (M 0 0) := by
    have h0 := congrFun (congrFun hadj_eq 0) 0
    simp only [adj, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero] at h0
    exact h0
  have h10_id : M 1 0 = -M.det * star (M 0 1) := by
    have h0 := congrFun (congrFun hadj_eq 1) 0
    simp only [adj, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at h0
    linear_combination -h0
  have hU10 : U_su 1 0 = -star (M 0 1) := rfl
  have hU11 : U_su 1 1 = star (M 0 0) := rfl
  refine ⟨hsu, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · change ‖M 0 0 - U_su 0 0‖ ≤ ‖M.det - 1‖
    change ‖M 0 0 - M 0 0‖ ≤ ‖M.det - 1‖; rw [sub_self, norm_zero]; exact norm_nonneg _
  · change ‖M 0 1 - U_su 0 1‖ ≤ ‖M.det - 1‖
    change ‖M 0 1 - M 0 1‖ ≤ ‖M.det - 1‖; rw [sub_self, norm_zero]; exact norm_nonneg _
  · change ‖M 1 0 - U_su 1 0‖ ≤ ‖M.det - 1‖
    rw [hU10, h10_id, show -M.det * star (M 0 1) - -star (M 0 1) = (1 - M.det) * star (M 0 1) by ring,
      norm_mul, norm_star, norm_sub_rev]
    calc ‖M.det - 1‖ * ‖M 0 1‖ ≤ ‖M.det - 1‖ * 1 := mul_le_mul_of_nonneg_left hnorm01 (norm_nonneg _)
      _ = ‖M.det - 1‖ := mul_one _
  · change ‖M 1 1 - U_su 1 1‖ ≤ ‖M.det - 1‖
    rw [hU11, h11_id, show M.det * star (M 0 0) - star (M 0 0) = (M.det - 1) * star (M 0 0) by ring,
      norm_mul, norm_star]
    calc ‖M.det - 1‖ * ‖M 0 0‖ ≤ ‖M.det - 1‖ * 1 := mul_le_mul_of_nonneg_left hnorm00 (norm_nonneg _)
      _ = ‖M.det - 1‖ := mul_one _

private lemma complex_norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma abs_sub_norm_le_norm {α : Type*} [SeminormedAddCommGroup α] (a b : α) :
    |‖a‖ - ‖b‖| ≤ ‖a - b‖ := by
  exact abs_norm_sub_norm_le a b

private lemma c_div_norm_eq_one (x y : ℝ) (h : 0 < x ^ 2 + y ^ 2) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I) / ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ)‖ = 1 := by
  have hr_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr h
  have hnum : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [complex_norm_sq_eq_re_im]
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
  have hden : ‖((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Real.sq_sqrt h.le]
  have hsq : ‖((x : ℂ) + (y : ℂ) * Complex.I) / ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ)‖ ^ 2 = 1 := by
    rw [norm_div, div_pow, hnum, hden, div_self h.ne']
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

private lemma c_div_sqrt_sq (x y : ℝ) (h : 0 ≤ x ^ 2 + y ^ 2) :
    ((((x : ℂ) + (y : ℂ) * Complex.I) / ((Real.sqrt (x ^ 2 + y ^ 2) : ℝ) : ℂ))) ^ 2 =
      ((((x ^ 2 - y ^ 2 : ℝ) : ℂ) + ((2 * x * y : ℝ) : ℂ) * Complex.I) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ)) := by
  rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt h]
  congr 1
  push_cast
  calc ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2
      = (x : ℂ) ^ 2 + 2 * (x : ℂ) * (y : ℂ) * Complex.I + (y : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = ((x : ℂ) ^ 2 - (y : ℂ) ^ 2) + 2 * (x : ℂ) * (y : ℂ) * Complex.I := by
        rw [Complex.I_sq]; ring

private lemma approxWNum_err_chain (B : ℕ) (hB : 102 ≤ B)
    (d_re d_im R1 hx hy Rw px py Dw0 : ℤ)
    (Mdet detA : ℂ) (hMdet_norm : ‖Mdet‖ = 1)
    (hdetA_eq : detA = (((d_re : ℝ) : ℂ) + ((d_im : ℝ) : ℂ) * Complex.I) / (((2 : ℝ) ^ (2 * B) : ℝ) : ℂ))
    (hdet_diff : ‖Mdet - detA‖ ≤ 6 * (1 / 2 : ℝ) ^ B)
    (hR1_ge_R : (2 : ℝ) ^ (2 * B - 2) ≤ (R1 : ℝ))
    (hR1_ge_1 : (1 : ℝ) ≤ (R1 : ℝ))
    (hR1_sq : (R1 : ℝ) ^ 2 ≤ (d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2)
    (hRw_ge_R : (2 : ℝ) ^ (2 * B - 2) ≤ (Rw : ℝ))
    (hRw_ge_1 : (1 : ℝ) ≤ (Rw : ℝ))
    (hRw_sq : (Rw : ℝ) ^ 2 ≤ (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2)
    (herr1 : ‖((((hx : ℝ) ^ 2 - (hy : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (hx : ℝ) * (hy : ℝ) : ℝ) : ℂ) * Complex.I) /
        (((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 : ℝ) : ℂ) -
      ((((d_re : ℝ) : ℂ) + ((d_im : ℝ) : ℂ) * Complex.I) /
        ((Real.sqrt ((d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2) : ℝ) : ℂ))‖ ≤ 21 / (R1 : ℝ))
    (herr2 : ‖((((px : ℝ) ^ 2 - (py : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (px : ℝ) * (py : ℝ) : ℝ) : ℂ) * Complex.I) /
        (((px : ℝ) ^ 2 + (py : ℝ) ^ 2 : ℝ) : ℂ) -
      ((((hx : ℝ) : ℂ) + ((hy : ℝ) : ℂ) * Complex.I) /
        ((Real.sqrt ((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2) : ℝ) : ℂ))‖ ≤ 21 / (Rw : ℝ))
    (hDw0_eq : Dw0 = px * px + py * py)
    (hDw0_pos : 0 < Dw0) :
    let wC : ℂ := ((px * px - py * py : ℤ) : ℝ) / (Dw0 : ℝ) + ((2 * px * py : ℤ) : ℝ) / (Dw0 : ℝ) * Complex.I
    ‖wC‖ = 1 ∧ ‖wC ^ 2 - Mdet‖ ≤ 14 * (1 / 2 : ℝ) ^ B := by
  dsimp only
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ B := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_def ▸ pow_pos (by norm_num) B
  have h2pow2B_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * B) := pow_pos (by norm_num) _
  obtain ⟨wC, hwC_def⟩ : ∃ x : ℂ, x = ((px * px - py * py : ℤ) : ℝ) / (Dw0 : ℝ) + ((2 * px * py : ℤ) : ℝ) / (Dw0 : ℝ) * Complex.I := ⟨_, rfl⟩
  rw [← hwC_def, ← hδ_def]
  rw [← hδ_def] at hdet_diff
  have hwC_norm : ‖wC‖ = 1 := by
    have hsq : ‖wC‖ ^ 2 = 1 := by
      rw [complex_norm_sq_eq_re_im, hwC_def]
      simp only [Complex.add_re, Complex.mul_re, Complex.div_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_ofReal, Complex.add_im,
        Complex.mul_im, Complex.div_im]
      have hdne : (Dw0 : ℝ) ≠ 0 := by exact_mod_cast hDw0_pos.ne'
      field_simp [hdne]; rw [hDw0_eq]; push_cast; ring
    rw [← Real.sqrt_sq (norm_nonneg wC), hsq, Real.sqrt_one]
  obtain ⟨hU, hhU_def⟩ : ∃ x : ℂ, x = (((hx : ℝ) : ℂ) + ((hy : ℝ) : ℂ) * Complex.I) / ((Real.sqrt ((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hwC_eq_h1 : ‖wC - hU‖ ≤ 21 / (Rw : ℝ) := by
    have heq1 : ((((px : ℝ) ^ 2 - (py : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (px : ℝ) * (py : ℝ) : ℝ) : ℂ) * Complex.I) / ((Dw0 : ℝ) : ℂ) = wC := by
      rw [hwC_def]; push_cast; rw [add_div, mul_div_right_comm]; ring
    rw [← heq1]
    have hDw0_eq_p : ((px : ℝ) ^ 2 + (py : ℝ) ^ 2) = (Dw0 : ℝ) := by rw [hDw0_eq]; push_cast; ring
    rw [← hDw0_eq_p, hhU_def]; exact herr2
  have hhU_norm : ‖hU‖ = 1 :=
    hhU_def ▸ c_div_norm_eq_one (hx : ℝ) (hy : ℝ) ((pow_pos (by linarith only [hRw_ge_1]) 2).trans_le hRw_sq)
  obtain ⟨dU, hdU_def⟩ : ∃ x : ℂ, x = (((d_re : ℝ) : ℂ) + ((d_im : ℝ) : ℂ) * Complex.I) / ((Real.sqrt ((d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hhU_sq_dU : ‖hU ^ 2 - dU‖ ≤ 21 / (R1 : ℝ) := by
    have hsq : hU ^ 2 =
        ((((hx : ℝ) ^ 2 - (hy : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (hx : ℝ) * (hy : ℝ) : ℝ) : ℂ) * Complex.I) /
          (((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 : ℝ) : ℂ) :=
      hhU_def ▸ c_div_sqrt_sq (hx : ℝ) (hy : ℝ) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hsq, hdU_def]; exact herr1
  have hwC_sq_hU_sq : ‖wC ^ 2 - hU ^ 2‖ ≤ 42 / (Rw : ℝ) := by
    rw [show wC ^ 2 - hU ^ 2 = (wC - hU) * (wC + hU) by ring, norm_mul]
    have hadd : ‖wC + hU‖ ≤ 2 := (norm_add_le wC hU).trans (by rw [hwC_norm, hhU_norm]; norm_num)
    exact (mul_le_mul hwC_eq_h1 hadd (norm_nonneg _) (div_nonneg (by norm_num) (by linarith only [hRw_ge_1]))).trans_eq (by ring)
  have hdU_detA : ‖dU - detA‖ ≤ 6 * δ := by
    obtain ⟨r1, hr1_def⟩ : ∃ x : ℝ, x = Real.sqrt ((d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2) := ⟨_, rfl⟩
    have hr1_pos : 0 < r1 :=
      hr1_def ▸ Real.sqrt_pos.mpr ((pow_pos (by linarith only [hR1_ge_1]) 2).trans_le hR1_sq)
    have hr1_ne : Real.sqrt ((d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2) ≠ 0 := (hr1_def ▸ hr1_pos).ne'
    have hr1_ne' : Real.sqrt ((d_im : ℝ) ^ 2 + (d_re : ℝ) ^ 2) ≠ 0 := by rw [add_comm]; exact hr1_ne
    have hratio : detA = ((r1 / (2 : ℝ) ^ (2 * B) : ℝ) : ℂ) * dU := by
      rw [hdU_def, hr1_def, hdetA_eq]; apply Complex.ext
      · simp only [Complex.div_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.I_re, Complex.I_im, Complex.normSq_ofReal]
        field_simp [h2pow2B_pos.ne', hr1_ne, hr1_ne']; ring
      · simp only [Complex.div_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.I_re, Complex.I_im, Complex.normSq_ofReal]
        field_simp [h2pow2B_pos.ne', hr1_ne, hr1_ne']; ring
    have hdU_norm : ‖dU‖ = 1 := by
      have hr12 : (0 : ℝ) < (d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2 :=
        (pow_pos (by linarith only [hR1_ge_1]) 2).trans_le hR1_sq
      have hsq : ‖dU‖ ^ 2 = 1 := by
        rw [hdU_def, norm_div, div_pow, complex_norm_sq_eq_re_im, Complex.norm_real, Real.norm_eq_abs]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, sq_abs, Real.sq_sqrt hr12.le]
        field_simp [hr12.ne']; ring
      rw [← Real.sqrt_sq (norm_nonneg dU), hsq, Real.sqrt_one]
    have hdetA_mag : ‖detA‖ = r1 / (2 : ℝ) ^ (2 * B) := by
      rw [hratio, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr1_pos h2pow2B_pos), hdU_norm, mul_one]
    rw [hratio, show dU - ((r1 / (2 : ℝ) ^ (2 * B) : ℝ) : ℂ) * dU = ((1 - r1 / (2 : ℝ) ^ (2 * B) : ℝ) : ℂ) * dU by push_cast; ring,
      norm_mul, hdU_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, ← hdetA_mag]
    have ht := abs_sub_norm_le_norm Mdet detA
    rw [hMdet_norm] at ht
    exact ht.trans hdet_diff
  have h2pow2B2_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * B - 2) := pow_pos (by norm_num) _
  have h2powB6_pos : (0 : ℝ) < (2 : ℝ) ^ (B + 6) := pow_pos (by norm_num) _
  have h2R_inv : (1 : ℝ) / (2 : ℝ) ^ (2 * B - 2) ≤ (1 / 2 : ℝ) ^ (B + 6) := by
    rw [one_div, one_div, inv_pow]
    have hpow : (2 : ℝ) ^ (B + 6) ≤ (2 : ℝ) ^ (2 * B - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact inv_anti₀ h2powB6_pos hpow
  have hR1_inv : 21 / (R1 : ℝ) ≤ δ := by
    have h1 := (div_le_div_of_nonneg_left (by norm_num) h2pow2B2_pos hR1_ge_R).trans_eq (by ring : 21 / (2 : ℝ) ^ (2 * B - 2) = 21 * (1 / (2 : ℝ) ^ (2 * B - 2)))
    have h2 := (mul_le_mul_of_nonneg_left h2R_inv (by norm_num)).trans_eq (by rw [hδ_def, pow_add]; ring : 21 * (1 / 2 : ℝ) ^ (B + 6) = (21 / 64 : ℝ) * δ)
    linarith only [h1.trans h2, hδ_pos]
  have hRw_inv : 42 / (Rw : ℝ) ≤ δ := by
    have h1 := (div_le_div_of_nonneg_left (by norm_num) h2pow2B2_pos hRw_ge_R).trans_eq (by ring : 42 / (2 : ℝ) ^ (2 * B - 2) = 42 * (1 / (2 : ℝ) ^ (2 * B - 2)))
    have h2 := (mul_le_mul_of_nonneg_left h2R_inv (by norm_num)).trans_eq (by rw [hδ_def, pow_add]; ring : 42 * (1 / 2 : ℝ) ^ (B + 6) = (42 / 64 : ℝ) * δ)
    linarith only [h1.trans h2, hδ_pos]
  have hwC_sq_det : ‖wC ^ 2 - Mdet‖ ≤ 14 * δ := by
    have h1 : ‖wC ^ 2 - Mdet‖ = ‖((wC ^ 2 - hU ^ 2) + (hU ^ 2 - dU)) + ((dU - detA) + (detA - Mdet))‖ := by ring_nf
    have h2 : ‖((wC ^ 2 - hU ^ 2) + (hU ^ 2 - dU)) + ((dU - detA) + (detA - Mdet))‖ ≤
        ‖wC ^ 2 - hU ^ 2‖ + ‖hU ^ 2 - dU‖ + (‖dU - detA‖ + ‖detA - Mdet‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    rw [norm_sub_rev detA Mdet] at h2
    linarith only [h1, h2, hwC_sq_hU_sq, hhU_sq_dU, hdU_detA, hdet_diff, hR1_inv, hRw_inv]
  exact ⟨hwC_norm, hwC_sq_det⟩

private lemma approxWNum_det_bounds (B : ℕ) (hB : 102 ≤ B) (a00 a01 a10 a11 : ℤ × ℤ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hM_det : ‖M.det‖ = 1)
    (hM_err : ‖M 0 0 - dyadicC B a00‖ ≤ (1 / 2 : ℝ) ^ B ∧
      ‖M 0 1 - dyadicC B a01‖ ≤ (1 / 2 : ℝ) ^ B ∧
      ‖M 1 0 - dyadicC B a10‖ ≤ (1 / 2 : ℝ) ^ B ∧
      ‖M 1 1 - dyadicC B a11‖ ≤ (1 / 2 : ℝ) ^ B)
    (hM_norm : ‖M 0 0‖ ≤ 1 ∧ ‖M 0 1‖ ≤ 1 ∧ ‖M 1 0‖ ≤ 1 ∧ ‖M 1 1‖ ≤ 1)
    (d_re d_im R1 hx hy Rw px py Dw0 : ℤ)
    (hd_re : d_re = a00.1 * a11.1 - a00.2 * a11.2 - (a01.1 * a10.1 - a01.2 * a10.2))
    (hd_im : d_im = a00.1 * a11.2 + a00.2 * a11.1 - (a01.1 * a10.2 + a01.2 * a10.1))
    (hR1 : R1 = (sqrtNat (d_re.natAbs * d_re.natAbs + d_im.natAbs * d_im.natAbs) : ℤ))
    (hhx : hx = if 0 ≤ d_re then R1 + d_re else d_im)
    (hhy : hy = if 0 ≤ d_re then d_im else R1 - d_re)
    (hRw : Rw = (sqrtNat ((hx * hx + hy * hy).natAbs) : ℤ))
    (hpx : px = if 0 ≤ hx then Rw + hx else hy)
    (hpy : py = if 0 ≤ hx then hy else Rw - hx)
    (hDw0 : Dw0 = px * px + py * py) :
    ‖M.det - ((((d_re : ℝ) : ℂ) + ((d_im : ℝ) : ℂ) * Complex.I) / (((2 : ℝ) ^ (2 * B) : ℝ) : ℂ))‖ ≤ 6 * (1 / 2 : ℝ) ^ B ∧
    (2 : ℝ) ^ (2 * B - 2) ≤ (R1 : ℝ) ∧ (1 : ℝ) ≤ (R1 : ℝ) ∧ (R1 : ℝ) ^ 2 ≤ (d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2 ∧
    (2 : ℝ) ^ (2 * B - 2) ≤ (Rw : ℝ) ∧ (1 : ℝ) ≤ (Rw : ℝ) ∧ (Rw : ℝ) ^ 2 ≤ (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 ∧
    ‖((((hx : ℝ) ^ 2 - (hy : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (hx : ℝ) * (hy : ℝ) : ℝ) : ℂ) * Complex.I) /
        (((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 : ℝ) : ℂ) -
      ((((d_re : ℝ) : ℂ) + ((d_im : ℝ) : ℂ) * Complex.I) /
        ((Real.sqrt ((d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2) : ℝ) : ℂ))‖ ≤ 21 / (R1 : ℝ) ∧
    ‖((((px : ℝ) ^ 2 - (py : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * (px : ℝ) * (py : ℝ) : ℝ) : ℂ) * Complex.I) /
        (((px : ℝ) ^ 2 + (py : ℝ) ^ 2 : ℝ) : ℂ) -
      ((((hx : ℝ) : ℂ) + ((hy : ℝ) : ℂ) * Complex.I) /
        ((Real.sqrt ((hx : ℝ) ^ 2 + (hy : ℝ) ^ 2) : ℝ) : ℂ))‖ ≤ 21 / (Rw : ℝ) ∧
    (2 : ℝ) ^ (4 * B - 3) ≤ (Dw0 : ℝ) ∧ 0 < Dw0 := by
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ B := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_def ▸ pow_pos (by norm_num) B
  have hδ_le_1 : δ ≤ 1 := hδ_def ▸ pow_le_one₀ (by norm_num) (by norm_num)
  have hδ_le_small : δ ≤ (1 / 2 : ℝ) ^ 102 := hδ_def ▸ pow_le_pow_of_le_one (by norm_num) (by norm_num) hB
  have hδ_lt_100 : 100 * δ ≤ 1 := by
    have hpow : (1 / 2 : ℝ) ^ 102 ≤ (1 / 2 : ℝ) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith only [hδ_le_small, hpow]
  rw [← hδ_def] at hM_err
  have hA_norm : ∀ z : ℤ × ℤ, ∀ m : ℂ, ‖m‖ ≤ 1 → ‖m - dyadicC B z‖ ≤ δ → ‖dyadicC B z‖ ≤ 1 + δ := by
    intro z m hm hmz
    have h1 := norm_add_le (dyadicC B z - m) m
    rw [sub_add_cancel, norm_sub_rev] at h1
    linarith only [h1, hm, hmz]
  have hA10 := hA_norm a10 (M 1 0) hM_norm.2.2.1 hM_err.2.2.1
  have hA11 := hA_norm a11 (M 1 1) hM_norm.2.2.2 hM_err.2.2.2
  obtain ⟨detA, hdetA_def⟩ : ∃ x : ℂ, x = dyadicC B a00 * dyadicC B a11 - dyadicC B a01 * dyadicC B a10 := ⟨_, rfl⟩
  have hdetA_eq : detA = (((d_re : ℝ) : ℂ) + ((d_im : ℝ) : ℂ) * Complex.I) / (((2 : ℝ) ^ (2 * B) : ℝ) : ℂ) := by
    have h2B : (2 : ℝ) ^ (2 * B) = (2 : ℝ) ^ B * (2 : ℝ) ^ B := by
      rw [show 2 * B = B + B by omega, pow_add]
    have hposB : (2 : ℝ) ^ B ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) B).ne'
    apply Complex.ext
    · simp only [hdetA_def, Complex.sub_re, Complex.mul_re, dyadicC_re, dyadicC_im,
        Complex.div_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.normSq_ofReal]
      rw [h2B, hd_re]; push_cast; field_simp [hposB]; ring
    · simp only [hdetA_def, Complex.sub_im, Complex.mul_im, dyadicC_im, dyadicC_re,
        Complex.div_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.normSq_ofReal]
      rw [h2B, hd_im]; push_cast; field_simp [hposB]; ring
  have hdet_mul_err : ∀ x0 x1 y0 y1 : ℂ, ‖x0‖ ≤ 1 → ‖y1‖ ≤ 1 + δ → ‖x0 - y0‖ ≤ δ → ‖x1 - y1‖ ≤ δ →
      ‖x0 * x1 - y0 * y1‖ ≤ 3 * δ := by
    intro x0 x1 y0 y1 hx0 hy1 hd0 hd1
    rw [show x0 * x1 - y0 * y1 = x0 * (x1 - y1) + (x0 - y0) * y1 by ring]
    have htr : ‖x0 * (x1 - y1) + (x0 - y0) * y1‖ ≤ ‖x0‖ * ‖x1 - y1‖ + ‖x0 - y0‖ * ‖y1‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    have hp1 : ‖x0‖ * ‖x1 - y1‖ ≤ 1 * δ := mul_le_mul hx0 hd1 (norm_nonneg _) zero_le_one
    have hp2 : ‖x0 - y0‖ * ‖y1‖ ≤ δ * (1 + δ) := mul_le_mul hd0 hy1 (norm_nonneg _) hδ_pos.le
    nlinarith only [hδ_pos, hδ_le_1, htr, hp1, hp2]
  have hdet_diff : ‖M.det - detA‖ ≤ 6 * δ := by
    rw [Matrix.det_fin_two, show M 0 0 * M 1 1 - M 0 1 * M 1 0 - detA =
        (M 0 0 * M 1 1 - dyadicC B a00 * dyadicC B a11) - (M 0 1 * M 1 0 - dyadicC B a01 * dyadicC B a10) by
      rw [hdetA_def]; ring]
    have h1 := hdet_mul_err (M 0 0) (M 1 1) (dyadicC B a00) (dyadicC B a11) hM_norm.1 hA11 hM_err.1 hM_err.2.2.2
    have h2 := hdet_mul_err (M 0 1) (M 1 0) (dyadicC B a01) (dyadicC B a10) hM_norm.2.1 hA10 hM_err.2.1 hM_err.2.2.1
    exact (norm_sub_le _ _).trans (by linarith only [h1, h2])
  have hdetA_norm_ge : (1 / 2 : ℝ) ≤ ‖detA‖ := by
    have ht := abs_sub_norm_le_norm M.det detA
    rw [hM_det] at ht
    linarith only [(abs_le.mp (ht.trans hdet_diff)).2, hδ_lt_100]
  have h2pow2B : (0 : ℝ) < (2 : ℝ) ^ (2 * B) := pow_pos (by norm_num) _
  have hdNum_norm_ge : (2 : ℝ) ^ (2 * B - 1) ≤ Real.sqrt ((d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2) := by
    have hnorm_eq : ‖detA‖ = Real.sqrt ((d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2) / (2 : ℝ) ^ (2 * B) := by
      rw [hdetA_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pow2B]
      congr 1
      have hsq : ‖((d_re : ℝ) : ℂ) + ((d_im : ℝ) : ℂ) * Complex.I‖ ^ 2 = (d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2 := by
        rw [complex_norm_sq_eq_re_im]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, mul_one, zero_add]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm_eq] at hdetA_norm_ge
    have hmul := mul_le_mul_of_nonneg_right hdetA_norm_ge h2pow2B.le
    rw [div_mul_cancel₀ _ h2pow2B.ne'] at hmul
    have h2eq : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * B) = (2 : ℝ) ^ (2 * B - 1) := by
      conv_lhs => rw [show 2 * B = (2 * B - 1) + 1 by omega, pow_add]
      ring
    linarith only [hmul, h2eq]
  obtain ⟨N1, hN1_def⟩ : ∃ x : ℕ, x = d_re.natAbs * d_re.natAbs + d_im.natAbs * d_im.natAbs := ⟨_, rfl⟩
  have hN1_eq : (N1 : ℝ) = (d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2 := by
    rw [hN1_def]; push_cast
    rw [natAbs_sq_cast_real, natAbs_sq_cast_real]; ring
  have hR1_eq : R1 = (Nat.sqrt N1 : ℤ) := by rw [hR1, ← hN1_def, sqrtNat_eq]
  have hR1_sq : (R1 : ℝ) ^ 2 ≤ (d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2 := by
    rw [← hN1_eq, hR1_eq]; exact int_sqrt_sq_le_real N1
  have hR1_hi : (d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2 ≤ ((R1 : ℝ) + 1) ^ 2 := by
    rw [← hN1_eq, hR1_eq]; exact real_le_int_sqrt_succ_sq N1
  have hR1_ge_pow : 2 ^ (2 * B - 2) ≤ R1.natAbs := by
    have h1 : (2 : ℝ) ^ (2 * B - 2) ≤ Real.sqrt ((d_re : ℝ) ^ 2 + (d_im : ℝ) ^ 2) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans hdNum_norm_ge
    have h2 := mul_self_le_mul_self (pow_nonneg (by norm_num) _) h1
    rw [← sq, Real.mul_self_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), ← hN1_eq] at h2
    rw [hR1_eq, Int.natAbs_natCast]
    exact two_pow_le_sqrt_of_real h2
  have hR1_ge_R : (2 : ℝ) ^ (2 * B - 2) ≤ (R1 : ℝ) := by
    rw [hR1_eq]; apply int_sqrt_ge_two_pow_real
    rw [hR1_eq, Int.natAbs_natCast] at hR1_ge_pow; exact hR1_ge_pow
  have hR1_ge_1 : (1 : ℝ) ≤ (R1 : ℝ) := (one_le_pow₀ (by norm_num)).trans hR1_ge_R
  have hstep1 := halfAngle_step_spec (d_re : ℝ) (d_im : ℝ) (R1 : ℝ) hR1_ge_1 hR1_sq hR1_hi
  dsimp only at hstep1
  obtain ⟨_, _, hd1_ge, herr1⟩ := hstep1
  have hhx_eq : (hx : ℝ) = if 0 ≤ (d_re : ℝ) then (R1 : ℝ) + (d_re : ℝ) else (d_im : ℝ) := by
    rw [hhx]; by_cases h : 0 ≤ d_re
    · have hr : 0 ≤ (d_re : ℝ) := by exact_mod_cast h
      simp only [h, hr, ↓reduceIte, Int.cast_add]
    · have hr : ¬ 0 ≤ (d_re : ℝ) := by exact_mod_cast h
      simp only [h, hr, ↓reduceIte]
  have hhy_eq : (hy : ℝ) = if 0 ≤ (d_re : ℝ) then (d_im : ℝ) else (R1 : ℝ) - (d_re : ℝ) := by
    rw [hhy]; by_cases h : 0 ≤ d_re
    · have hr : 0 ≤ (d_re : ℝ) := by exact_mod_cast h
      simp only [h, hr, ↓reduceIte]
    · have hr : ¬ 0 ≤ (d_re : ℝ) := by exact_mod_cast h
      simp only [h, hr, ↓reduceIte, Int.cast_sub]
  obtain ⟨Nh, hNh_def⟩ : ∃ x : ℕ, x = (hx * hx + hy * hy).natAbs := ⟨_, rfl⟩
  have hNh_eq : (Nh : ℝ) = (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 := by
    have hnn : 0 ≤ hx * hx + hy * hy := add_nonneg (mul_self_nonneg hx) (mul_self_nonneg hy)
    have habs : ((Nh : ℕ) : ℤ) = hx * hx + hy * hy := hNh_def ▸ Int.natAbs_of_nonneg hnn
    have hz : ((Nh : ℤ) : ℝ) = ((hx * hx + hy * hy : ℤ) : ℝ) := congrArg Int.cast habs
    push_cast at hz; linarith only [hz]
  have hRw_eq : Rw = (Nat.sqrt Nh : ℤ) := by rw [hRw, ← hNh_def, sqrtNat_eq]
  have hRw_sq : (Rw : ℝ) ^ 2 ≤ (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 := by
    rw [← hNh_eq, hRw_eq]; exact int_sqrt_sq_le_real Nh
  have hRw_hi : (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 ≤ ((Rw : ℝ) + 1) ^ 2 := by
    rw [← hNh_eq, hRw_eq]; exact real_le_int_sqrt_succ_sq Nh
  have hRw_ge_R1 : R1.natAbs ≤ Rw.natAbs := by
    have hsqN : R1.natAbs * R1.natAbs ≤ Nh := by
      have h1 : (R1 : ℝ) ^ 2 ≤ (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 := by
        have hhd : 2 * (R1 : ℝ) ^ 2 ≤ (hx : ℝ) ^ 2 + (hy : ℝ) ^ 2 := by
          rw [hhx_eq, hhy_eq]; exact hd1_ge
        nlinarith only [hhd, sq_nonneg (R1 : ℝ)]
      have h2 : ((R1.natAbs * R1.natAbs : ℕ) : ℝ) ≤ (Nh : ℝ) := by
        have hR1_eq_r : (R1.natAbs : ℝ) = (R1 : ℝ) := by
          rw [hR1_eq, Int.natAbs_natCast]; push_cast; rfl
        rw [hNh_eq]; push_cast; rw [hR1_eq_r, ← sq]; exact h1
      exact_mod_cast h2
    rw [hRw_eq, Int.natAbs_natCast]; exact nat_sqrt_ge_of_sq_le hsqN
  have hRw_ge_pow : 2 ^ (2 * B - 2) ≤ Rw.natAbs := hR1_ge_pow.trans hRw_ge_R1
  have hRw_ge_R : (2 : ℝ) ^ (2 * B - 2) ≤ (Rw : ℝ) := by
    rw [hRw_eq]; apply int_sqrt_ge_two_pow_real
    rw [hRw_eq, Int.natAbs_natCast] at hRw_ge_pow; exact hRw_ge_pow
  have hRw_ge_1 : (1 : ℝ) ≤ (Rw : ℝ) := (one_le_pow₀ (by norm_num)).trans hRw_ge_R
  have hstep2 := halfAngle_step_spec (hx : ℝ) (hy : ℝ) (Rw : ℝ) hRw_ge_1 hRw_sq hRw_hi
  dsimp only at hstep2
  obtain ⟨_, _, hd2_ge, herr2⟩ := hstep2
  have hpx_eq : (px : ℝ) = if 0 ≤ (hx : ℝ) then (Rw : ℝ) + (hx : ℝ) else (hy : ℝ) := by
    rw [hpx]; by_cases h : 0 ≤ hx
    · have hr : 0 ≤ (hx : ℝ) := by exact_mod_cast h
      simp only [h, hr, ↓reduceIte, Int.cast_add]
    · have hr : ¬ 0 ≤ (hx : ℝ) := by exact_mod_cast h
      simp only [h, hr, ↓reduceIte]
  have hpy_eq : (py : ℝ) = if 0 ≤ (hx : ℝ) then (hy : ℝ) else (Rw : ℝ) - (hx : ℝ) := by
    rw [hpy]; by_cases h : 0 ≤ hx
    · have hr : 0 ≤ (hx : ℝ) := by exact_mod_cast h
      simp only [h, hr, ↓reduceIte]
    · have hr : ¬ 0 ≤ (hx : ℝ) := by exact_mod_cast h
      simp only [h, hr, ↓reduceIte, Int.cast_sub]
  have hDw0_ge2Rw : 2 * (Rw : ℝ) ^ 2 ≤ (Dw0 : ℝ) := by
    have hpush : (Dw0 : ℝ) = (px : ℝ) ^ 2 + (py : ℝ) ^ 2 := by rw [hDw0]; push_cast; ring
    rw [hpush, hpx_eq, hpy_eq]; exact hd2_ge
  have hDw0_pos : 0 < Dw0 := by
    have hRw_pos : (0 : ℝ) < (Rw : ℝ) := by linarith only [hRw_ge_1]
    have hpos : (0 : ℝ) < 2 * (Rw : ℝ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hRw_pos)
    exact_mod_cast hpos.trans_le hDw0_ge2Rw
  have hDw0_ge_4B3 : (2 : ℝ) ^ (4 * B - 3) ≤ (Dw0 : ℝ) := by
    have hRsq : (2 : ℝ) ^ (4 * B - 4) ≤ (Rw : ℝ) ^ 2 := by
      have h : ((2 : ℝ) ^ (2 * B - 2)) ^ 2 ≤ (Rw : ℝ) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (pow_nonneg (by norm_num) _) hRw_ge_R
      rwa [← pow_mul, show (2 * B - 2) * 2 = 4 * B - 4 by omega] at h
    have hpow : (2 : ℝ) ^ (4 * B - 3) = 2 * (2 : ℝ) ^ (4 * B - 4) := by
      conv_lhs => rw [show 4 * B - 3 = (4 * B - 4) + 1 by omega, pow_add]
      ring
    linarith only [hRsq, hpow, hDw0_ge2Rw]
  rw [← hhx_eq, ← hhy_eq] at herr1
  rw [← hpx_eq, ← hpy_eq] at herr2
  rw [← hdetA_eq, ← hδ_def]
  exact ⟨hdet_diff, hR1_ge_R, hR1_ge_1, hR1_sq, hRw_ge_R, hRw_ge_1, hRw_sq, herr1, herr2, hDw0_ge_4B3, hDw0_pos⟩

private lemma approxWNum_bit_bounds (B : ℕ) (a00 a01 a10 a11 : ℤ × ℤ)
    (ha_b : ∀ z ∈ [a00, a01, a10, a11], z.1.natAbs ≤ 2 ^ B + 1 ∧ z.2.natAbs ≤ 2 ^ B + 1)
    (d_re d_im R1 hx hy Rw px py Dw0 : ℤ)
    (hd_re : d_re = a00.1 * a11.1 - a00.2 * a11.2 - (a01.1 * a10.1 - a01.2 * a10.2))
    (hd_im : d_im = a00.1 * a11.2 + a00.2 * a11.1 - (a01.1 * a10.2 + a01.2 * a10.1))
    (hR1 : R1 = (sqrtNat (d_re.natAbs * d_re.natAbs + d_im.natAbs * d_im.natAbs) : ℤ))
    (hhx : hx = if 0 ≤ d_re then R1 + d_re else d_im)
    (hhy : hy = if 0 ≤ d_re then d_im else R1 - d_re)
    (hRw : Rw = (sqrtNat ((hx * hx + hy * hy).natAbs) : ℤ))
    (hpx : px = if 0 ≤ hx then Rw + hx else hy)
    (hpy : py = if 0 ≤ hx then hy else Rw - hx)
    (hDw0 : Dw0 = px * px + py * py) :
    (px * px - py * py).natAbs ≤ 2 ^ (4 * B + 15) ∧
    (2 * px * py).natAbs ≤ 2 ^ (4 * B + 15) ∧
    Dw0.natAbs ≤ 2 ^ (4 * B + 15) := by
  obtain ⟨P1, hP1_def⟩ : ∃ x : ℕ, x = 2 ^ (B + 1) := ⟨_, rfl⟩
  obtain ⟨P2, hP2_def⟩ : ∃ x : ℕ, x = 2 ^ (2 * B + 2) := ⟨_, rfl⟩
  obtain ⟨W_b, hWb_def⟩ : ∃ x : ℕ, x = 2 ^ (4 * B + 15) := ⟨_, rfl⟩
  have hP12 : P1 * P1 = P2 := by rw [hP1_def, hP2_def, ← pow_add]; congr 1; omega
  have hP1 : ∀ z ∈ [a00, a01, a10, a11], z.1.natAbs ≤ P1 ∧ z.2.natAbs ≤ P1 := by
    intro z hz
    have ⟨h1, h2⟩ := ha_b z hz
    have hpow : 2 ^ B + 1 ≤ P1 := by
      rw [hP1_def, pow_succ]; have : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide); omega
    exact ⟨h1.trans hpow, h2.trans hpow⟩
  have ha00_b := hP1 a00 (by simp)
  have ha01_b := hP1 a01 (by simp)
  have ha10_b := hP1 a10 (by simp)
  have ha11_b := hP1 a11 (by simp)
  have hd_re_b : d_re.natAbs ≤ 4 * P2 := by
    rw [hd_re]
    have h1 := Int.natAbs_sub_le (a00.1 * a11.1 - a00.2 * a11.2) (a01.1 * a10.1 - a01.2 * a10.2)
    have h2 := Int.natAbs_sub_le (a00.1 * a11.1) (a00.2 * a11.2)
    have h3 := Int.natAbs_sub_le (a01.1 * a10.1) (a01.2 * a10.2)
    simp only [Int.natAbs_mul] at h2 h3
    have p1 := Nat.mul_le_mul ha00_b.1 ha11_b.1
    have p2 := Nat.mul_le_mul ha00_b.2 ha11_b.2
    have p3 := Nat.mul_le_mul ha01_b.1 ha10_b.1
    have p4 := Nat.mul_le_mul ha01_b.2 ha10_b.2
    rw [hP12] at p1 p2 p3 p4; omega
  have hd_im_b : d_im.natAbs ≤ 4 * P2 := by
    rw [hd_im]
    have h1 := Int.natAbs_sub_le (a00.1 * a11.2 + a00.2 * a11.1) (a01.1 * a10.2 + a01.2 * a10.1)
    have h2 := Int.natAbs_add_le (a00.1 * a11.2) (a00.2 * a11.1)
    have h3 := Int.natAbs_add_le (a01.1 * a10.2) (a01.2 * a10.1)
    simp only [Int.natAbs_mul] at h2 h3
    have p1 := Nat.mul_le_mul ha00_b.1 ha11_b.2
    have p2 := Nat.mul_le_mul ha00_b.2 ha11_b.1
    have p3 := Nat.mul_le_mul ha01_b.1 ha10_b.2
    have p4 := Nat.mul_le_mul ha01_b.2 ha10_b.1
    rw [hP12] at p1 p2 p3 p4; omega
  have hR1_b : R1.natAbs ≤ 8 * P2 := by
    rw [hR1, sqrtNat_eq, Int.natAbs_natCast]
    apply nat_sqrt_le_of_le_sq
    have p1 := Nat.mul_le_mul hd_re_b hd_re_b
    have p2 := Nat.mul_le_mul hd_im_b hd_im_b
    have hid : ∀ x : ℕ, 4 * x * (4 * x) + 4 * x * (4 * x) ≤ 8 * x * (8 * x) := fun x => by
      have h1 : 4 * x * (4 * x) + 4 * x * (4 * x) = 32 * (x * x) := by ring
      have h2 : 8 * x * (8 * x) = 64 * (x * x) := by ring
      rw [h1, h2]; exact Nat.mul_le_mul_right (x * x) (by decide)
    exact (Nat.add_le_add p1 p2).trans (hid P2)
  have hhx_b : hx.natAbs ≤ 12 * P2 := by
    rw [hhx]; split_ifs
    · exact (Int.natAbs_add_le R1 d_re).trans
        ((Nat.add_le_add hR1_b hd_re_b).trans_eq (Nat.add_mul 8 4 P2).symm)
    · exact hd_im_b.trans (Nat.mul_le_mul_right P2 (by decide))
  have hhy_b : hy.natAbs ≤ 12 * P2 := by
    rw [hhy]; split_ifs
    · exact hd_im_b.trans (Nat.mul_le_mul_right P2 (by decide))
    · exact (Int.natAbs_sub_le R1 d_re).trans
        ((Nat.add_le_add hR1_b hd_re_b).trans_eq (Nat.add_mul 8 4 P2).symm)
  have hRw_b : Rw.natAbs ≤ 20 * P2 := by
    rw [hRw, sqrtNat_eq, Int.natAbs_natCast]
    apply nat_sqrt_le_of_le_sq
    have hNh_le : (hx * hx + hy * hy).natAbs ≤ hx.natAbs * hx.natAbs + hy.natAbs * hy.natAbs := by
      have h1 := Int.natAbs_add_le (hx * hx) (hy * hy)
      simp only [Int.natAbs_mul] at h1; exact h1
    have p1 := Nat.mul_le_mul hhx_b hhx_b
    have p2 := Nat.mul_le_mul hhy_b hhy_b
    have hid : ∀ x : ℕ, 12 * x * (12 * x) + 12 * x * (12 * x) ≤ 20 * x * (20 * x) := fun x => by
      have h1 : 12 * x * (12 * x) + 12 * x * (12 * x) = 288 * (x * x) := by ring
      have h2 : 20 * x * (20 * x) = 400 * (x * x) := by ring
      rw [h1, h2]; exact Nat.mul_le_mul_right (x * x) (by decide)
    exact hNh_le.trans ((Nat.add_le_add p1 p2).trans (hid P2))
  have hpx_b : px.natAbs ≤ 32 * P2 := by
    rw [hpx]; split_ifs
    · exact (Int.natAbs_add_le Rw hx).trans
        ((Nat.add_le_add hRw_b hhx_b).trans_eq (Nat.add_mul 20 12 P2).symm)
    · exact hhy_b.trans (Nat.mul_le_mul_right P2 (by decide))
  have hpy_b : py.natAbs ≤ 32 * P2 := by
    rw [hpy]; split_ifs
    · exact hhy_b.trans (Nat.mul_le_mul_right P2 (by decide))
    · exact (Int.natAbs_sub_le Rw hx).trans
        ((Nat.add_le_add hRw_b hhx_b).trans_eq (Nat.add_mul 20 12 P2).symm)
  have hP2_sq_W : 2048 * (P2 * P2) = W_b := by
    rw [hP2_def, hWb_def, show 2048 = 2 ^ 11 by decide, ← pow_add, ← pow_add]
    congr 1; omega
  have hpx2 := Nat.mul_le_mul hpx_b hpx_b
  have hpy2 := Nat.mul_le_mul hpy_b hpy_b
  have hpxy := Nat.mul_le_mul hpx_b hpy_b
  have h32_sum : ∀ x : ℕ, 32 * x * (32 * x) + 32 * x * (32 * x) = 2048 * (x * x) := fun x => by ring
  have h32_two : ∀ x : ℕ, 2 * (32 * x * (32 * x)) = 2048 * (x * x) := fun x => by ring
  rw [← hWb_def]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Int.natAbs_sub_le (px * px) (py * py)
    simp only [Int.natAbs_mul] at h1
    exact h1.trans ((Nat.add_le_add hpx2 hpy2).trans_eq ((h32_sum P2).trans hP2_sq_W))
  · have h1 : (2 * px * py).natAbs = 2 * (px.natAbs * py.natAbs) := by
      rw [Int.natAbs_mul, Int.natAbs_mul, mul_assoc]; rfl
    rw [h1]
    exact (Nat.mul_le_mul_left 2 hpxy).trans_eq ((h32_two P2).trans hP2_sq_W)
  · have h1 := Int.natAbs_add_le (px * px) (py * py)
    simp only [Int.natAbs_mul] at h1
    rw [hDw0]; exact h1.trans ((Nat.add_le_add hpx2 hpy2).trans_eq ((h32_sum P2).trans hP2_sq_W))

private lemma approxWNum_val_spec (B : ℕ) (hB : 102 ≤ B)
    (a00 a01 a10 a11 : ℤ × ℤ)
    (ha_b : ∀ z ∈ [a00, a01, a10, a11], z.1.natAbs ≤ 2 ^ B + 1 ∧ z.2.natAbs ≤ 2 ^ B + 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hM_det : ‖M.det‖ = 1)
    (hM_err : ‖M 0 0 - dyadicC B a00‖ ≤ (1 / 2 : ℝ) ^ B ∧
      ‖M 0 1 - dyadicC B a01‖ ≤ (1 / 2 : ℝ) ^ B ∧
      ‖M 1 0 - dyadicC B a10‖ ≤ (1 / 2 : ℝ) ^ B ∧
      ‖M 1 1 - dyadicC B a11‖ ≤ (1 / 2 : ℝ) ^ B)
    (hM_norm : ‖M 0 0‖ ≤ 1 ∧ ‖M 0 1‖ ≤ 1 ∧ ‖M 1 0‖ ≤ 1 ∧ ‖M 1 1‖ ≤ 1) :
    let w := approxWNum ((a00, a01), (a10, a11))
    let wC : ℂ := ((w.1 : ℝ) : ℂ) / ((w.2.2 : ℝ) : ℂ) + ((w.2.1 : ℝ) : ℂ) / ((w.2.2 : ℝ) : ℂ) * Complex.I
    0 < w.2.2 ∧
    (2 : ℝ) ^ (4 * B - 3) ≤ (w.2.2 : ℝ) ∧
    w.1.natAbs ≤ 2 ^ (4 * B + 15) ∧
    w.2.1.natAbs ≤ 2 ^ (4 * B + 15) ∧
    w.2.2 ≤ 2 ^ (4 * B + 15) ∧
    ‖wC‖ = 1 ∧
    ‖wC ^ 2 - M.det‖ ≤ 14 * (1 / 2 : ℝ) ^ B := by
  dsimp only
  obtain ⟨d_re, hd_re⟩ : ∃ x : ℤ, x = a00.1 * a11.1 - a00.2 * a11.2 - (a01.1 * a10.1 - a01.2 * a10.2) := ⟨_, rfl⟩
  obtain ⟨d_im, hd_im⟩ : ∃ x : ℤ, x = a00.1 * a11.2 + a00.2 * a11.1 - (a01.1 * a10.2 + a01.2 * a10.1) := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ x : ℤ, x = (sqrtNat (d_re.natAbs * d_re.natAbs + d_im.natAbs * d_im.natAbs) : ℤ) := ⟨_, rfl⟩
  obtain ⟨hx, hhx⟩ : ∃ x : ℤ, x = if 0 ≤ d_re then R1 + d_re else d_im := ⟨_, rfl⟩
  obtain ⟨hy, hhy⟩ : ∃ x : ℤ, x = if 0 ≤ d_re then d_im else R1 - d_re := ⟨_, rfl⟩
  obtain ⟨Rw, hRw⟩ : ∃ x : ℤ, x = (sqrtNat ((hx * hx + hy * hy).natAbs) : ℤ) := ⟨_, rfl⟩
  obtain ⟨px, hpx⟩ : ∃ x : ℤ, x = if 0 ≤ hx then Rw + hx else hy := ⟨_, rfl⟩
  obtain ⟨py, hpy⟩ : ∃ x : ℤ, x = if 0 ≤ hx then hy else Rw - hx := ⟨_, rfl⟩
  obtain ⟨Dw0, hDw0⟩ : ∃ x : ℤ, x = px * px + py * py := ⟨_, rfl⟩
  obtain ⟨hdet_diff, hR1_ge_R, hR1_ge_1, hR1_sq, hRw_ge_R, hRw_ge_1, hRw_sq, herr1, herr2, hDw0_ge_4B3, hDw0_pos⟩ :=
    approxWNum_det_bounds B hB a00 a01 a10 a11 M hM_det hM_err hM_norm d_re d_im R1 hx hy Rw px py Dw0
      hd_re hd_im hR1 hhx hhy hRw hpx hpy hDw0
  obtain ⟨hw1_b, hw2_b, hDw0_b⟩ :=
    approxWNum_bit_bounds B a00 a01 a10 a11 ha_b d_re d_im R1 hx hy Rw px py Dw0
      hd_re hd_im hR1 hhx hhy hRw hpx hpy hDw0
  have hw_eq : approxWNum ((a00, a01), (a10, a11)) = (px * px - py * py, (2 * px * py, Dw0.natAbs)) := by
    unfold approxWNum
    dsimp only
    rw [← hd_re, ← hd_im, ← hR1, ← hhx, ← hhy, ← hRw, ← hpx, ← hpy, ← hDw0]
    exact if_neg (by omega)
  rw [hw_eq]; dsimp only
  have hDw0_cast : (Dw0.natAbs : ℝ) = (Dw0 : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hDw0_pos.le]
  rw [hDw0_cast]
  have hchain := approxWNum_err_chain B hB d_re d_im R1 hx hy Rw px py Dw0 M.det _ hM_det
    rfl hdet_diff hR1_ge_R hR1_ge_1 hR1_sq hRw_ge_R hRw_ge_1 hRw_sq herr1 herr2 hDw0 hDw0_pos
  dsimp only at hchain
  exact ⟨Int.natAbs_pos.mpr hDw0_pos.ne', hDw0_ge_4B3, hw1_b, hw2_b, hDw0_b, hchain.1, hchain.2⟩

private lemma nat_pow_add_one_le_succ (b : ℕ) : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
  rw [pow_succ, mul_two]
  exact Nat.add_le_add_left (Nat.one_le_pow b 2 (by decide)) (2 ^ b)

private lemma approxToSu2PairP_phase_part (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM_unit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (wC : ℂ) (hwC_norm : ‖wC‖ = 1) (δ : ℝ) (hwC_sq_det : ‖wC ^ 2 - M.det‖ ≤ 14 * δ) :
    let V_exact : Matrix (Fin 2) (Fin 2) ℂ := star wC • M
    let U_su_mat : Matrix (Fin 2) (Fin 2) ℂ := !![V_exact 0 0, V_exact 0 1; -star (V_exact 0 1), star (V_exact 0 0)]
    wC * star wC = 1 ∧ ‖star wC‖ = 1 ∧
    (∃ U_su : SU 2, U_su.1 = U_su_mat ∧
      (∀ i j : Fin 2, ‖V_exact i j - U_su_mat i j‖ ≤ 14 * δ) ∧
      quatNormSq (suToQuat U_su) = 1 ∧ quatMat (suToQuat U_su) = U_su_mat ∧
      |(suToQuat U_su).w| ≤ 1 ∧ |(suToQuat U_su).x| ≤ 1 ∧ |(suToQuat U_su).y| ≤ 1 ∧ |(suToQuat U_su).z| ≤ 1) := by
  dsimp only
  have hwC_mul_star : wC * star wC = 1 := by
    have hns : Complex.normSq wC = 1 := by rw [Complex.normSq_eq_norm_sq, hwC_norm]; ring
    rw [show star wC = (starRingEnd ℂ) wC from rfl, Complex.mul_conj, hns]; simp
  have hstar_norm : ‖star wC‖ = 1 := by rw [norm_star, hwC_norm]
  obtain ⟨V_exact, hV_def⟩ : ∃ V : Matrix (Fin 2) (Fin 2) ℂ, V = star wC • M := ⟨_, rfl⟩
  rw [← hV_def]
  have hV_unit : V_exact ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change V_exact * V_exactᴴ = 1
    have hm : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM_unit
    rw [hV_def, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hm]
    have hst : star wC * star (star wC) = 1 := by
      rw [star_star, mul_comm]; exact hwC_mul_star
    change (star wC * star (star wC)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [hst, one_smul]
  have hV_det : ‖V_exact.det - 1‖ ≤ 14 * δ := by
    have hd : V_exact.det = (star wC) ^ 2 * M.det := by
      rw [hV_def]; simp only [Matrix.det_smul, Fintype.card_fin]
    rw [hd, show (star wC) ^ 2 * M.det - 1 = (star wC) ^ 2 * (M.det - wC ^ 2) by
      calc (star wC) ^ 2 * M.det - 1 = (star wC) ^ 2 * M.det - (wC * star wC) ^ 2 := by rw [hwC_mul_star]; ring
        _ = (star wC) ^ 2 * (M.det - wC ^ 2) := by ring]
    rw [norm_mul, norm_pow, hstar_norm, one_pow, one_mul, norm_sub_rev]
    exact hwC_sq_det
  have hU_su_approx := unitary_two_by_two_su_approx hV_unit
  dsimp only at hU_su_approx
  obtain ⟨U_su_mat, hU_def⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      U = !![V_exact 0 0, V_exact 0 1; -star (V_exact 0 1), star (V_exact 0 0)] := ⟨_, rfl⟩
  rw [← hU_def]
  refine ⟨hwC_mul_star, hstar_norm, ⟨U_su_mat, hU_def ▸ hU_su_approx.1⟩, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j; rw [hU_def]; exact (hU_su_approx.2 i j).trans hV_det
  · exact suToQuat_normSq _
  · exact suToQuat_mat _
  · exact quat_coords_abs_le_one _ (suToQuat_normSq _)

private lemma approxToSu2PairP_m0_part (B : ℕ) (δ : ℝ) (hδ_pos : 0 < δ) (hδ_100 : 100 * δ ≤ 1)
    (M U_su_mat : Matrix (Fin 2) (Fin 2) ℂ) (wC : ℂ) (hwC_norm : ‖wC‖ = 1) (hstar_norm : ‖star wC‖ = 1)
    (a00 a01 a10 a11 : ℤ × ℤ)
    (hM_err : ∀ i j : Fin 2, ‖M i j - dyadicC B (if i = 0 then (if j = 0 then a00 else a01) else (if j = 0 then a10 else a11))‖ ≤ δ)
    (hV_Usu_err : ∀ i j : Fin 2, ‖(star wC • M) i j - U_su_mat i j‖ ≤ 14 * δ)
    (cw sw : ℤ) (Dw0Nat : ℕ) (hDw0_nat_pos : 0 < Dw0Nat)
    (mw0 mx0 my0 mz0 : ℤ)
    (hmw0_def : mw0 = (cw * a00.1 + sw * a00.2) + (cw * a11.1 + sw * a11.2))
    (hmx0_def : mx0 = -((cw * a01.2 - sw * a01.1) + (cw * a10.2 - sw * a10.1)))
    (hmy0_def : my0 = (cw * a10.1 + sw * a10.2) - (cw * a01.1 + sw * a01.2))
    (hmz0_def : mz0 = (cw * a11.2 - sw * a11.1) - (cw * a00.2 - sw * a00.1))
    (hwC_re : wC.re = (cw : ℝ) / Dw0Nat) (hwC_im : wC.im = (sw : ℝ) / Dw0Nat)
    (qsu : Quat) (hqsu_norm : quatNormSq qsu = 1) (hqsu_mat : quatMat qsu = U_su_mat) :
    let S : ℝ := (Dw0Nat : ℝ) * (2 : ℝ) ^ B
    let vw : ℝ := (mw0 : ℝ) / (2 * S)
    let vx : ℝ := (mx0 : ℝ) / (2 * S)
    let vy : ℝ := (my0 : ℝ) / (2 * S)
    let vz : ℝ := (mz0 : ℝ) / (2 * S)
    let r_sc : ℝ := Real.sqrt (vw ^ 2 + vx ^ 2 + vy ^ 2 + vz ^ 2)
    0 < S ∧
    (|vw - qsu.w| ≤ 15 * δ ∧ |vx - qsu.x| ≤ 15 * δ ∧ |vy - qsu.y| ≤ 15 * δ ∧ |vz - qsu.z| ≤ 15 * δ) ∧
    |r_sc - 1| ≤ 30 * δ ∧ (1 / 2 : ℝ) ≤ r_sc ∧ 0 < r_sc := by
  dsimp only
  have hS_pos : 0 < (Dw0Nat : ℝ) * (2 : ℝ) ^ B :=
    mul_pos (Nat.cast_pos.mpr hDw0_nat_pos) (pow_pos (by norm_num : (0 : ℝ) < 2) B)
  obtain ⟨S, hS_eq⟩ : ∃ S : ℝ, S = (Dw0Nat : ℝ) * (2 : ℝ) ^ B := ⟨_, rfl⟩
  rw [← hS_eq] at hS_pos ⊢
  obtain ⟨m00, hm00⟩ : ∃ m : ℂ, m = ((cw * a00.1 + sw * a00.2 : ℤ) : ℝ) + ((cw * a00.2 - sw * a00.1 : ℤ) : ℝ) * Complex.I := ⟨_, rfl⟩
  obtain ⟨m01, hm01⟩ : ∃ m : ℂ, m = ((cw * a01.1 + sw * a01.2 : ℤ) : ℝ) + ((cw * a01.2 - sw * a01.1 : ℤ) : ℝ) * Complex.I := ⟨_, rfl⟩
  obtain ⟨m10, hm10⟩ : ∃ m : ℂ, m = ((cw * a10.1 + sw * a10.2 : ℤ) : ℝ) + ((cw * a10.2 - sw * a10.1 : ℤ) : ℝ) * Complex.I := ⟨_, rfl⟩
  obtain ⟨m11, hm11⟩ : ∃ m : ℂ, m = ((cw * a11.1 + sw * a11.2 : ℤ) : ℝ) + ((cw * a11.2 - sw * a11.1 : ℤ) : ℝ) * Complex.I := ⟨_, rfl⟩
  have hm_eq : ∀ z : ℤ × ℤ, ∀ (mr mi : ℤ),
      mr = cw * z.1 + sw * z.2 → mi = cw * z.2 - sw * z.1 →
      (((mr : ℝ) : ℂ) + ((mi : ℝ) : ℂ) * Complex.I) / (S : ℂ) = star wC * dyadicC B z := by
    intro z mr mi hmr hmi
    rw [hmr, hmi]
    have hdne : (Dw0Nat : ℝ) ≠ 0 := (Nat.cast_pos.mpr hDw0_nat_pos).ne'
    have h2ne : (2 : ℝ) ^ B ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) B).ne'
    have hlhs : (((((cw * z.1 + sw * z.2 : ℤ) : ℝ) : ℂ) + (((cw * z.2 - sw * z.1 : ℤ) : ℝ) : ℂ) * Complex.I) / (S : ℂ)) =
        ((((cw * z.1 + sw * z.2 : ℤ) : ℝ) / S : ℝ) : ℂ) + ((((cw * z.2 - sw * z.1 : ℤ) : ℝ) / S : ℝ) : ℂ) * Complex.I := by
      rw [add_div, mul_div_right_comm, ← Complex.ofReal_div, ← Complex.ofReal_div]
    rw [hlhs]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, Complex.star_def,
        Complex.conj_re, Complex.conj_im, dyadicC_re, dyadicC_im, hwC_re, hwC_im]
      rw [hS_eq]; push_cast; field_simp [hdne, h2ne]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.star_def,
        Complex.conj_re, Complex.conj_im, dyadicC_re, dyadicC_im, hwC_re, hwC_im]
      rw [hS_eq]; push_cast; field_simp [hdne, h2ne]; ring
  have hm00_eq : m00 / (S : ℂ) = star wC * dyadicC B a00 := hm00 ▸ hm_eq a00 _ _ rfl rfl
  have hm01_eq : m01 / (S : ℂ) = star wC * dyadicC B a01 := hm01 ▸ hm_eq a01 _ _ rfl rfl
  have hm10_eq : m10 / (S : ℂ) = star wC * dyadicC B a10 := hm10 ▸ hm_eq a10 _ _ rfl rfl
  have hm11_eq : m11 / (S : ℂ) = star wC * dyadicC B a11 := hm11 ▸ hm_eq a11 _ _ rfl rfl
  have herr_entry : ∀ (mc : ℂ) (zc : ℤ × ℤ) (i j : Fin 2),
      mc / (S : ℂ) = star wC * dyadicC B zc →
      ‖M i j - dyadicC B zc‖ ≤ δ →
      ‖mc / (S : ℂ) - U_su_mat i j‖ ≤ 15 * δ := by
    intro mc zc i j hmc hdz
    have h1 : ‖star wC * dyadicC B zc - (star wC • M) i j‖ ≤ δ := by
      change ‖star wC * dyadicC B zc - star wC * M i j‖ ≤ δ
      rw [← mul_sub, norm_mul, hstar_norm, one_mul, norm_sub_rev]
      exact hdz
    calc ‖mc / (S : ℂ) - U_su_mat i j‖
        = ‖star wC * dyadicC B zc - U_su_mat i j‖ := by rw [hmc]
      _ = ‖(star wC * dyadicC B zc - (star wC • M) i j) + ((star wC • M) i j - U_su_mat i j)‖ := by ring_nf
      _ ≤ ‖star wC * dyadicC B zc - (star wC • M) i j‖ + ‖(star wC • M) i j - U_su_mat i j‖ := norm_add_le _ _
      _ ≤ 15 * δ := by linarith only [h1, hV_Usu_err i j]
  have hm_e00 := herr_entry m00 a00 0 0 hm00_eq (hM_err 0 0)
  have hm_e01 := herr_entry m01 a01 0 1 hm01_eq (hM_err 0 1)
  have hm_e10 := herr_entry m10 a10 1 0 hm10_eq (hM_err 1 0)
  have hm_e11 := herr_entry m11 a11 1 1 hm11_eq (hM_err 1 1)
  have h00 := congrFun (congrFun hqsu_mat 0) 0
  have h01 := congrFun (congrFun hqsu_mat 0) 1
  have h10 := congrFun (congrFun hqsu_mat 1) 0
  have h11 := congrFun (congrFun hqsu_mat 1) 1
  simp only [quatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01 h10 h11
  have hw_q : qsu.w = (U_su_mat 0 0 + U_su_mat 1 1).re / 2 := by
    have hr0 := congrArg Complex.re h00; have hr1 := congrArg Complex.re h11
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero] at hr0 hr1
    simp only [Complex.add_re]; linarith only [hr0, hr1]
  have hx_q : qsu.x = -(U_su_mat 0 1 + U_su_mat 1 0).im / 2 := by
    have hi0 := congrArg Complex.im h01; have hi1 := congrArg Complex.im h10
    simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub] at hi0 hi1
    simp only [Complex.add_im]; linarith only [hi0, hi1]
  have hy_q : qsu.y = (U_su_mat 1 0 - U_su_mat 0 1).re / 2 := by
    have hr0 := congrArg Complex.re h01; have hr1 := congrArg Complex.re h10
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] at hr0 hr1
    simp only [Complex.sub_re]; linarith only [hr0, hr1]
  have hz_q : qsu.z = (U_su_mat 1 1 - U_su_mat 0 0).im / 2 := by
    have hi0 := congrArg Complex.im h00; have hi1 := congrArg Complex.im h11
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub] at hi0 hi1
    simp only [Complex.sub_im]; linarith only [hi0, hi1]
  have hre_div : ∀ c : ℂ, (c / (S : ℂ)).re = c.re / S := fun c => by
    simp only [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
    field_simp [hS_pos.ne']; ring
  have him_div : ∀ c : ℂ, (c / (S : ℂ)).im = c.im / S := fun c => by
    simp only [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
    field_simp [hS_pos.ne']; ring
  have hre_mk : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).re = a := fun a b => by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him_mk : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * Complex.I).im = b := fun a b => by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re]; ring
  have hm00re : m00.re = ((cw * a00.1 + sw * a00.2 : ℤ) : ℝ) := hm00 ▸ hre_mk _ _
  have hm00im : m00.im = ((cw * a00.2 - sw * a00.1 : ℤ) : ℝ) := hm00 ▸ him_mk _ _
  have hm01re : m01.re = ((cw * a01.1 + sw * a01.2 : ℤ) : ℝ) := hm01 ▸ hre_mk _ _
  have hm01im : m01.im = ((cw * a01.2 - sw * a01.1 : ℤ) : ℝ) := hm01 ▸ him_mk _ _
  have hm10re : m10.re = ((cw * a10.1 + sw * a10.2 : ℤ) : ℝ) := hm10 ▸ hre_mk _ _
  have hm10im : m10.im = ((cw * a10.2 - sw * a10.1 : ℤ) : ℝ) := hm10 ▸ him_mk _ _
  have hm11re : m11.re = ((cw * a11.1 + sw * a11.2 : ℤ) : ℝ) := hm11 ▸ hre_mk _ _
  have hm11im : m11.im = ((cw * a11.2 - sw * a11.1 : ℤ) : ℝ) := hm11 ▸ him_mk _ _
  have hmw_eq : (mw0 : ℝ) / (2 * S) = (m00 / (S : ℂ) + m11 / (S : ℂ)).re / 2 := by
    rw [hmw0_def, Complex.add_re, hre_div, hre_div, hm00re, hm11re]; push_cast; ring
  have hmx_eq : (mx0 : ℝ) / (2 * S) = -(m01 / (S : ℂ) + m10 / (S : ℂ)).im / 2 := by
    rw [hmx0_def, Complex.add_im, him_div, him_div, hm01im, hm10im]; push_cast; ring
  have hmy_eq : (my0 : ℝ) / (2 * S) = (m10 / (S : ℂ) - m01 / (S : ℂ)).re / 2 := by
    rw [hmy0_def, Complex.sub_re, hre_div, hre_div, hm10re, hm01re]; push_cast; ring
  have hmz_eq : (mz0 : ℝ) / (2 * S) = (m11 / (S : ℂ) - m00 / (S : ℂ)).im / 2 := by
    rw [hmz0_def, Complex.sub_im, him_div, him_div, hm11im, hm00im]; push_cast; ring
  have hv_err :
      |(mw0 : ℝ) / (2 * S) - qsu.w| ≤ 15 * δ ∧
      |(mx0 : ℝ) / (2 * S) - qsu.x| ≤ 15 * δ ∧
      |(my0 : ℝ) / (2 * S) - qsu.y| ≤ 15 * δ ∧
      |(mz0 : ℝ) / (2 * S) - qsu.z| ≤ 15 * δ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmw_eq, hw_q, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |((m00 / (S : ℂ) - U_su_mat 0 0) + (m11 / (S : ℂ) - U_su_mat 1 1)).re| ≤
          ‖m00 / (S : ℂ) - U_su_mat 0 0‖ + ‖m11 / (S : ℂ) - U_su_mat 1 1‖ :=
        (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
      have heq : (m00 / (S : ℂ) + m11 / (S : ℂ)).re - (U_su_mat 0 0 + U_su_mat 1 1).re =
          ((m00 / (S : ℂ) - U_su_mat 0 0) + (m11 / (S : ℂ) - U_su_mat 1 1)).re := by
        simp only [Complex.add_re, Complex.sub_re]; ring
      rw [heq]; linarith only [h1, hm_e00, hm_e11]
    · rw [hmx_eq, hx_q]
      rw [show -(m01 / (S : ℂ) + m10 / (S : ℂ)).im / 2 - -(U_su_mat 0 1 + U_su_mat 1 0).im / 2 =
          -(((m01 / (S : ℂ) - U_su_mat 0 1) + (m10 / (S : ℂ) - U_su_mat 1 0)).im) / 2 by
        simp only [Complex.add_im, Complex.sub_im]; ring]
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |((m01 / (S : ℂ) - U_su_mat 0 1) + (m10 / (S : ℂ) - U_su_mat 1 0)).im| ≤
          ‖m01 / (S : ℂ) - U_su_mat 0 1‖ + ‖m10 / (S : ℂ) - U_su_mat 1 0‖ :=
        (Complex.abs_im_le_norm _).trans (norm_add_le _ _)
      linarith only [h1, hm_e01, hm_e10]
    · rw [hmy_eq, hy_q, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |((m10 / (S : ℂ) - U_su_mat 1 0) - (m01 / (S : ℂ) - U_su_mat 0 1)).re| ≤
          ‖m10 / (S : ℂ) - U_su_mat 1 0‖ + ‖m01 / (S : ℂ) - U_su_mat 0 1‖ :=
        (Complex.abs_re_le_norm _).trans (norm_sub_le _ _)
      have heq : (m10 / (S : ℂ) - m01 / (S : ℂ)).re - (U_su_mat 1 0 - U_su_mat 0 1).re =
          ((m10 / (S : ℂ) - U_su_mat 1 0) - (m01 / (S : ℂ) - U_su_mat 0 1)).re := by
        simp only [Complex.sub_re]; ring
      rw [heq]; linarith only [h1, hm_e10, hm_e01]
    · rw [hmz_eq, hz_q, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |((m11 / (S : ℂ) - U_su_mat 1 1) - (m00 / (S : ℂ) - U_su_mat 0 0)).im| ≤
          ‖m11 / (S : ℂ) - U_su_mat 1 1‖ + ‖m00 / (S : ℂ) - U_su_mat 0 0‖ :=
        (Complex.abs_im_le_norm _).trans (norm_sub_le _ _)
      have heq : (m11 / (S : ℂ) - m00 / (S : ℂ)).im - (U_su_mat 1 1 - U_su_mat 0 0).im =
          ((m11 / (S : ℂ) - U_su_mat 1 1) - (m00 / (S : ℂ) - U_su_mat 0 0)).im := by
        simp only [Complex.sub_im]; ring
      rw [heq]; linarith only [h1, hm_e11, hm_e00]
  have hr_sc_pre := vec4_unit_norm_err _ _ _ _ _ _ _ _ (15 * δ)
    (mul_nonneg (by norm_num) hδ_pos.le) hqsu_norm
    hv_err.1 hv_err.2.1 hv_err.2.2.1 hv_err.2.2.2
  refine ⟨hS_pos, hv_err, by linarith only [hr_sc_pre],
    by linarith only [(abs_le.mp hr_sc_pre).1, hδ_100],
    by linarith only [(abs_le.mp hr_sc_pre).1, hδ_100]⟩

private lemma approxToSu2PairP_m0_bounds (B : ℕ) (cw sw : ℤ)
    (hw1_b : cw.natAbs ≤ 2 ^ (4 * B + 15)) (hw2_b : sw.natAbs ≤ 2 ^ (4 * B + 15))
    (a00 a01 a10 a11 : ℤ × ℤ)
    (ha_b : ∀ z ∈ [a00, a01, a10, a11], z.1.natAbs ≤ 2 ^ (B + 1) ∧ z.2.natAbs ≤ 2 ^ (B + 1))
    (mw0 mx0 my0 mz0 : ℤ)
    (hmw0_def : mw0 = (cw * a00.1 + sw * a00.2) + (cw * a11.1 + sw * a11.2))
    (hmx0_def : mx0 = -((cw * a01.2 - sw * a01.1) + (cw * a10.2 - sw * a10.1)))
    (hmy0_def : my0 = (cw * a10.1 + sw * a10.2) - (cw * a01.1 + sw * a01.2))
    (hmz0_def : mz0 = (cw * a11.2 - sw * a11.1) - (cw * a00.2 - sw * a00.1)) :
    mw0.natAbs ≤ 2 ^ (5 * B + 18) ∧ mx0.natAbs ≤ 2 ^ (5 * B + 18) ∧
    my0.natAbs ≤ 2 ^ (5 * B + 18) ∧ mz0.natAbs ≤ 2 ^ (5 * B + 18) := by
  obtain ⟨M4, hM4_def⟩ : ∃ x : ℕ, x = 2 ^ (5 * B + 18) := ⟨_, rfl⟩
  obtain ⟨W_b, hWb_def⟩ : ∃ x : ℕ, x = 2 ^ (4 * B + 15) := ⟨_, rfl⟩
  obtain ⟨P1, hP1_def⟩ : ∃ x : ℕ, x = 2 ^ (B + 1) := ⟨_, rfl⟩
  rw [← hWb_def] at hw1_b hw2_b
  rw [← hP1_def] at ha_b
  rw [← hM4_def]
  have hW_P1_M4 : 4 * (W_b * P1) = M4 := by
    rw [hWb_def, hP1_def, hM4_def, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_add]
    congr 1; omega
  have hm_ij_b : ∀ z : ℤ × ℤ, (z.1.natAbs ≤ P1 ∧ z.2.natAbs ≤ P1) →
      (cw * z.1 + sw * z.2).natAbs ≤ 2 * (W_b * P1) ∧
      (cw * z.2 - sw * z.1).natAbs ≤ 2 * (W_b * P1) := by
    intro z ⟨hz1, hz2⟩
    refine ⟨?_, ?_⟩
    · have h := Int.natAbs_add_le (cw * z.1) (sw * z.2)
      simp only [Int.natAbs_mul] at h
      exact h.trans ((Nat.add_le_add (Nat.mul_le_mul hw1_b hz1) (Nat.mul_le_mul hw2_b hz2)).trans_eq (two_mul _).symm)
    · have h := Int.natAbs_sub_le (cw * z.2) (sw * z.1)
      simp only [Int.natAbs_mul] at h
      exact h.trans ((Nat.add_le_add (Nat.mul_le_mul hw1_b hz2) (Nat.mul_le_mul hw2_b hz1)).trans_eq (two_mul _).symm)
  have ha00_b := ha_b a00 (by simp)
  have ha01_b := ha_b a01 (by simp)
  have ha10_b := ha_b a10 (by simp)
  have ha11_b := ha_b a11 (by simp)
  have hb00 := hm_ij_b a00 ha00_b
  have hb01 := hm_ij_b a01 ha01_b
  have hb10 := hm_ij_b a10 ha10_b
  have hb11 := hm_ij_b a11 ha11_b
  have h2_plus_2 : 2 * (W_b * P1) + 2 * (W_b * P1) = M4 := by
    rw [← hW_P1_M4, ← two_mul, ← mul_assoc]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmw0_def]; exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hb00.1 hb11.1).trans_eq h2_plus_2)
  · rw [hmx0_def, Int.natAbs_neg]; exact (Int.natAbs_add_le _ _).trans ((Nat.add_le_add hb01.2 hb10.2).trans_eq h2_plus_2)
  · rw [hmy0_def]; exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add hb10.1 hb01.1).trans_eq h2_plus_2)
  · rw [hmz0_def]; exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add hb11.2 hb00.2).trans_eq h2_plus_2)

private lemma approxToSu2PairP_proj_part (B : ℕ) (hB : 102 ≤ B) (δ : ℝ) (hδ_eq : δ = (1 / 2 : ℝ) ^ B)
    (hδ_pos : 0 < δ) (Dw0Nat : ℕ) (hDw0_ge_4B3 : (2 : ℝ) ^ (4 * B - 3) ≤ (Dw0Nat : ℝ))
    (mw0 mx0 my0 mz0 : ℤ)
    (hm0_b : mw0.natAbs ≤ 2 ^ (5 * B + 18) ∧ mx0.natAbs ≤ 2 ^ (5 * B + 18) ∧
      my0.natAbs ≤ 2 ^ (5 * B + 18) ∧ mz0.natAbs ≤ 2 ^ (5 * B + 18))
    (S r_sc : ℝ) (hS_eq : S = (Dw0Nat : ℝ) * (2 : ℝ) ^ B) (hS_pos : 0 < S)
    (hr_sc_err : |r_sc - 1| ≤ 30 * δ) (hr_sc_ge_half : (1 / 2 : ℝ) ≤ r_sc) (hr_sc_pos : 0 < r_sc)
    (qsu : Quat) (hqsu_coords : |qsu.w| ≤ 1 ∧ |qsu.x| ≤ 1 ∧ |qsu.y| ≤ 1 ∧ |qsu.z| ≤ 1)
    (hv_err :
      |(mw0 : ℝ) / (2 * S) - qsu.w| ≤ 15 * δ ∧
      |(mx0 : ℝ) / (2 * S) - qsu.x| ≤ 15 * δ ∧
      |(my0 : ℝ) / (2 * S) - qsu.y| ≤ 15 * δ ∧
      |(mz0 : ℝ) / (2 * S) - qsu.z| ≤ 15 * δ)
    (hr_sc_eq : r_sc = Real.sqrt (((mw0 : ℝ) / (2 * S)) ^ 2 +
      ((mx0 : ℝ) / (2 * S)) ^ 2 +
      ((my0 : ℝ) / (2 * S)) ^ 2 +
      ((mz0 : ℝ) / (2 * S)) ^ 2)) :
    0 < (approxProj3 ((mw0, mx0), (my0, mz0))).2 ∧
    quatNormSq (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))) = 1 ∧
    quatZBitsOk (10 * B + 41, approxProj3 ((mw0, mx0), (my0, mz0))) = true ∧
    |(quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).w - qsu.w| ≤ 91 * δ ∧
    |(quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).x - qsu.x| ≤ 91 * δ ∧
    |(quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).y - qsu.y| ≤ 91 * δ ∧
    |(quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).z - qsu.z| ≤ 91 * δ := by
  have hS_ge_pow : (2 : ℝ) ^ (5 * B - 4) ≤ 2 * S := by
    have hmul : 2 * (2 : ℝ) ^ (4 * B - 3) * (2 : ℝ) ^ B ≤ 2 * (Dw0Nat : ℝ) * (2 : ℝ) ^ B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDw0_ge_4B3 (by norm_num : (0 : ℝ) ≤ 2))
        (pow_nonneg (by norm_num) B)
    have heq : 2 * (2 : ℝ) ^ (4 * B - 3) * (2 : ℝ) ^ B = (2 : ℝ) ^ (5 * B - 2) := by
      conv_rhs => rw [show 5 * B - 2 = 1 + (4 * B - 3) + B by omega, pow_add, pow_add]
      ring
    have hsub : (2 : ℝ) ^ (5 * B - 4) ≤ (2 : ℝ) ^ (5 * B - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [hmul, heq, hsub, hS_eq]
  have hr4_ge_pow : (2 : ℝ) ^ (5 * B - 5) ≤ (2 * S) * r_sc := by
    have h1 : (2 : ℝ) ^ (5 * B - 4) * (1 / 2 : ℝ) ≤ (2 * S) * r_sc :=
      mul_le_mul hS_ge_pow hr_sc_ge_half (by norm_num) (mul_nonneg (by norm_num) hS_pos.le)
    have heq : (2 : ℝ) ^ (5 * B - 4) * (1 / 2 : ℝ) = (2 : ℝ) ^ (5 * B - 5) := by
      conv_lhs => rw [show 5 * B - 4 = (5 * B - 5) + 1 by omega, pow_add]
      ring
    linarith only [h1, heq]
  have hr4_eq : Real.sqrt ((mw0 : ℝ) ^ 2 + (mx0 : ℝ) ^ 2 + (my0 : ℝ) ^ 2 + (mz0 : ℝ) ^ 2) = (2 * S) * r_sc := by
    have hsum : (mw0 : ℝ) ^ 2 + (mx0 : ℝ) ^ 2 + (my0 : ℝ) ^ 2 + (mz0 : ℝ) ^ 2 =
        (2 * S) ^ 2 * ((((mw0 : ℝ) / (2 * S)) ^ 2 + ((mx0 : ℝ) / (2 * S)) ^ 2) +
          ((my0 : ℝ) / (2 * S)) ^ 2 + ((mz0 : ℝ) / (2 * S)) ^ 2) := by
      field_simp [hS_pos.ne']
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith only [hS_pos]), ← hr_sc_eq]
  have hp3 := approxProj3_val_spec mw0 mx0 my0 mz0 B (2 ^ (5 * B + 18)) (by omega) (two_pow_5B18_sq B).le
    hm0_b ((2 * S) * r_sc) (mul_pos (by linarith only [hS_pos]) hr_sc_pos) hr4_ge_pow hr4_eq
  dsimp only at hp3
  obtain ⟨hqU0_D, hqU0_norm, hqU0_bits, hp3_w, hp3_x, hp3_y, hp3_z⟩ := hp3
  have h5B_inv : 12 / (2 : ℝ) ^ (5 * B - 6) ≤ δ := by
    have hsub : (2 : ℝ) ^ (B + 4) ≤ (2 : ℝ) ^ (5 * B - 6) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 12 / (2 : ℝ) ^ (5 * B - 6) ≤ 12 / (2 : ℝ) ^ (B + 4) :=
          div_le_div_of_nonneg_left (by norm_num) (pow_pos (by norm_num) _) hsub
      _ = (12 / 16 : ℝ) * δ := by rw [hδ_eq, pow_add, one_div, inv_pow]; ring
      _ ≤ δ := by linarith only [hδ_pos]
  have hnorm_inv : ∀ v_i q_i : ℝ, |q_i| ≤ 1 → |v_i - q_i| ≤ 15 * δ → |v_i / r_sc - q_i| ≤ 90 * δ := by
    intro v_i q_i hqi hvi
    have h1 : |(v_i - q_i) / r_sc| ≤ 30 * δ := by
      rw [abs_div, abs_of_pos hr_sc_pos]
      have hdiv := div_le_div₀ (mul_nonneg (by norm_num) hδ_pos.le) hvi (by norm_num : (0 : ℝ) < 1 / 2) hr_sc_ge_half
      linarith only [hdiv]
    have h2 : |q_i * ((1 - r_sc) / r_sc)| ≤ 60 * δ := by
      rw [abs_mul, abs_div, abs_of_pos hr_sc_pos]
      have hsub : |1 - r_sc| ≤ 30 * δ := by rw [abs_sub_comm]; exact hr_sc_err
      have hdiv := div_le_div₀ (mul_nonneg (by norm_num) hδ_pos.le) hsub (by norm_num : (0 : ℝ) < 1 / 2) hr_sc_ge_half
      have hqnon : 0 ≤ |1 - r_sc| / r_sc := div_nonneg (abs_nonneg _) hr_sc_pos.le
      calc |q_i| * (|1 - r_sc| / r_sc) ≤ 1 * (60 * δ) :=
            mul_le_mul hqi (by linarith only [hdiv]) hqnon zero_le_one
        _ = 60 * δ := one_mul _
    rw [show v_i / r_sc - q_i = (v_i - q_i) / r_sc + q_i * ((1 - r_sc) / r_sc) by field_simp [hr_sc_pos.ne']; ring]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  have hcomp : ∀ (qz : ℝ) (v0_i : ℤ) (q_i : ℝ),
      |qz - (v0_i : ℝ) / ((2 * S) * r_sc)| ≤ δ →
      |q_i| ≤ 1 → |(v0_i : ℝ) / (2 * S) - q_i| ≤ 15 * δ →
      |qz - q_i| ≤ 91 * δ := by
    intro qz v0_i q_i hqz hqi hvi_err
    have hdiv_eq : (v0_i : ℝ) / ((2 * S) * r_sc) = ((v0_i : ℝ) / (2 * S)) / r_sc := by ring
    rw [hdiv_eq] at hqz
    have hpart2 : |((v0_i : ℝ) / (2 * S)) / r_sc - q_i| ≤ 90 * δ := hnorm_inv _ _ hqi hvi_err
    calc |qz - q_i| ≤ |qz - ((v0_i : ℝ) / (2 * S)) / r_sc| + |((v0_i : ℝ) / (2 * S)) / r_sc - q_i| :=
          abs_sub_le _ _ _
      _ ≤ δ + 90 * δ := add_le_add hqz hpart2
      _ = 91 * δ := by ring
  exact ⟨hqU0_D, hqU0_norm, hqU0_bits,
    hcomp (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).w mw0 qsu.w (hp3_w.trans h5B_inv) hqsu_coords.1 hv_err.1,
    hcomp (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).x mx0 qsu.x (hp3_x.trans h5B_inv) hqsu_coords.2.1 hv_err.2.1,
    hcomp (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).y my0 qsu.y (hp3_y.trans h5B_inv) hqsu_coords.2.2.1 hv_err.2.2.1,
    hcomp (quatZVal (approxProj3 ((mw0, mx0), (my0, mz0)))).z mz0 qsu.z (hp3_z.trans h5B_inv) hqsu_coords.2.2.2 hv_err.2.2.2⟩

private lemma approxToSu2PairP_core (U : Matrix (Qubits 1) (Qubits 1) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (k : ℕ) (a : Qubits 1 → Qubits 1 → ℤ × ℤ)
    (ha_err : ∀ i j, ‖U i j - dyadicC (4 * k + 102) (a i j)‖ ≤ (1 / 2 : ℝ) ^ (4 * k + 102))
    (hle_all : ∀ i j, (a i j).1.natAbs ≤ 2 ^ (4 * k + 102) + 1 ∧ (a i j).2.natAbs ≤ 2 ^ (4 * k + 102) + 1) :
    let B := 4 * k + 102
    let a00 := a (fun _ => false) (fun _ => false)
    let a01 := a (fun _ => false) (fun _ => true)
    let a10 := a (fun _ => true) (fun _ => false)
    let a11 := a (fun _ => true) (fun _ => true)
    let ap : U2ApproxP := ((a00, a01), (a10, a11))
    let qp := approxToSu2PairP ap
    0 < qp.1.2 ∧ 0 < qp.2.2 ∧
    quatNormSq (quatZVal qp.1) = 1 ∧ quatNormSq (quatZVal qp.2) = 1 ∧
    quatZBitsOk (10 * B + 41, qp.1) = true ∧
    quatZBitsOk (10 * B + 41, qp.2) = true ∧
    (∃ (_ : quatNormSq (quatZVal qp.2) = 1),
      ∀ i j : Fin 2, ‖(((quatMat (quatZVal qp.1)) 0 0) • quatMat (quatZVal qp.2) - toFin2 U) i j‖ <
        (1 / 2 : ℝ) ^ (k + 12)) := by
  dsimp only
  obtain ⟨B, hB_eq⟩ : ∃ B : ℕ, B = 4 * k + 102 := ⟨_, rfl⟩
  rw [← hB_eq] at ha_err hle_all ⊢
  obtain ⟨a00, ha00⟩ : ∃ z, z = a (fun _ => false) (fun _ => false) := ⟨_, rfl⟩
  obtain ⟨a01, ha01⟩ : ∃ z, z = a (fun _ => false) (fun _ => true) := ⟨_, rfl⟩
  obtain ⟨a10, ha10⟩ : ∃ z, z = a (fun _ => true) (fun _ => false) := ⟨_, rfl⟩
  obtain ⟨a11, ha11⟩ : ∃ z, z = a (fun _ => true) (fun _ => true) := ⟨_, rfl⟩
  rw [← ha00, ← ha01, ← ha10, ← ha11]
  have hB102 : 102 ≤ B := by omega
  obtain ⟨M, hM_eq⟩ : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M = toFin2 U := ⟨_, rfl⟩
  have hM_unit : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := hM_eq ▸ toFin2_mem_unitary hU
  have hM_det_norm : ‖M.det‖ = 1 := unitary_fin2_det_norm hM_unit
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = (1 / 2 : ℝ) ^ B := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_eq ▸ pow_pos (by norm_num) B
  have hδ_le_small : δ ≤ (1 / 2 : ℝ) ^ 102 := hδ_eq ▸ pow_le_pow_of_le_one (by norm_num) (by norm_num) hB102
  have hδ_lt_100 : 100 * δ ≤ 1 := by
    have hpow : (1 / 2 : ℝ) ^ 102 ≤ (1 / 2 : ℝ) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith only [hδ_le_small, hpow]
  have hM_err4 : ‖M 0 0 - dyadicC B a00‖ ≤ δ ∧ ‖M 0 1 - dyadicC B a01‖ ≤ δ ∧
      ‖M 1 0 - dyadicC B a10‖ ≤ δ ∧ ‖M 1 1 - dyadicC B a11‖ ≤ δ := by
    rw [hM_eq, hδ_eq, ha00, ha01, ha10, ha11]
    exact ⟨ha_err _ _, ha_err _ _, ha_err _ _, ha_err _ _⟩
  have hM_norm4 : ‖M 0 0‖ ≤ 1 ∧ ‖M 0 1‖ ≤ 1 ∧ ‖M 1 0‖ ≤ 1 ∧ ‖M 1 1‖ ≤ 1 := by
    rw [hM_eq]
    exact ⟨unitary_entry_norm_le_one U hU _ _, unitary_entry_norm_le_one U hU _ _,
      unitary_entry_norm_le_one U hU _ _, unitary_entry_norm_le_one U hU _ _⟩
  have hM_err : ∀ i j : Fin 2, ‖M i j - dyadicC B (if i = 0 then (if j = 0 then a00 else a01) else (if j = 0 then a10 else a11))‖ ≤ δ := by
    intro i j; fin_cases i <;> fin_cases j <;> [exact hM_err4.1; exact hM_err4.2.1; exact hM_err4.2.2.1; exact hM_err4.2.2.2]
  have ha_b4 : ∀ z ∈ [a00, a01, a10, a11], z.1.natAbs ≤ 2 ^ B + 1 ∧ z.2.natAbs ≤ 2 ^ B + 1 := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [ha00]; exact hle_all _ _
    · rcases List.mem_cons.mp hz with rfl | hz
      · rw [ha01]; exact hle_all _ _
      · rcases List.mem_cons.mp hz with rfl | hz
        · rw [ha10]; exact hle_all _ _
        · rw [List.mem_singleton.mp hz, ha11]; exact hle_all _ _
  have hw := approxWNum_val_spec B hB102 a00 a01 a10 a11 ha_b4 M hM_det_norm (hδ_eq ▸ hM_err4) hM_norm4
  dsimp only at hw
  obtain ⟨hDw0_nat_pos, hDw0_ge_4B3, hw1_b, hw2_b, hDw0_b, hwC_norm, hwC_sq_det⟩ := hw
  rw [← hδ_eq] at hwC_sq_det
  obtain ⟨w, hw_eq⟩ : ∃ w, w = approxWNum ((a00, a01), (a10, a11)) := ⟨_, rfl⟩
  obtain ⟨cw, sw, Dw0Nat, hw_tri⟩ : ∃ a b c, w = (a, (b, c)) := ⟨w.1, w.2.1, w.2.2, rfl⟩
  rw [← hw_eq, hw_tri] at hDw0_nat_pos hDw0_ge_4B3 hw1_b hw2_b hDw0_b hwC_norm hwC_sq_det
  dsimp only at hDw0_nat_pos hDw0_ge_4B3 hw1_b hw2_b hDw0_b hwC_norm hwC_sq_det
  obtain ⟨v0, hv0_eq⟩ : ∃ v, v = approxM0Vec (cw, (sw, Dw0Nat)) ((a00, a01), (a10, a11)) := ⟨_, rfl⟩
  obtain ⟨mw0, mx0, my0, mz0, hvec⟩ : ∃ a b c d : ℤ, v0 = ((a, b), (c, d)) :=
    ⟨v0.1.1, v0.1.2, v0.2.1, v0.2.2, rfl⟩
  have hv_eq : ((mw0, mx0), (my0, mz0)) = approxM0Vec (cw, (sw, Dw0Nat)) ((a00, a01), (a10, a11)) :=
    (hv0_eq ▸ hvec).symm
  have hmw0_def : mw0 = (cw * a00.1 + sw * a00.2) + (cw * a11.1 + sw * a11.2) :=
    congrArg (fun p : (ℤ × ℤ) × ℤ × ℤ => p.1.1) hv_eq
  have hmx0_def : mx0 = -((cw * a01.2 - sw * a01.1) + (cw * a10.2 - sw * a10.1)) :=
    congrArg (fun p : (ℤ × ℤ) × ℤ × ℤ => p.1.2) hv_eq
  have hmy0_def : my0 = (cw * a10.1 + sw * a10.2) - (cw * a01.1 + sw * a01.2) :=
    congrArg (fun p : (ℤ × ℤ) × ℤ × ℤ => p.2.1) hv_eq
  have hmz0_def : mz0 = (cw * a11.2 - sw * a11.1) - (cw * a00.2 - sw * a00.1) :=
    congrArg (fun p : (ℤ × ℤ) × ℤ × ℤ => p.2.2) hv_eq
  obtain ⟨wC, hwC_def⟩ : ∃ z : ℂ, z = ((cw : ℝ) : ℂ) / ((Dw0Nat : ℝ) : ℂ) + ((sw : ℝ) : ℂ) / ((Dw0Nat : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hwC_def] at hwC_norm hwC_sq_det
  have hwC_re : wC.re = (cw : ℝ) / Dw0Nat := by
    rw [hwC_def, ← Complex.ofReal_div, ← Complex.ofReal_div]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hwC_im : wC.im = (sw : ℝ) / Dw0Nat := by
    rw [hwC_def, ← Complex.ofReal_div, ← Complex.ofReal_div]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]; ring
  have hqPhase_eq : (approxToSu2PairP ((a00, a01), (a10, a11))).1 = (((cw, 0), (0, -sw)), Dw0Nat) := by
    change (let w := approxWNum ((a00, a01), (a10, a11)); (((w.1, 0), (0, -w.2.1)), w.2.2)) = _
    rw [← hw_eq, hw_tri]
  have hqPhase_D : 0 < (approxToSu2PairP ((a00, a01), (a10, a11))).1.2 := hqPhase_eq ▸ hDw0_nat_pos
  have hqPhase_norm : quatNormSq (quatZVal (approxToSu2PairP ((a00, a01), (a10, a11))).1) = 1 := by
    have hsq : ‖wC‖ ^ 2 = 1 := by rw [hwC_norm]; ring
    rw [complex_norm_sq_eq_re_im] at hsq
    have hneg_im : ((-sw : ℤ) : ℝ) / Dw0Nat = -wC.im := by rw [hwC_im]; push_cast; ring
    have h0 : ((0 : ℤ) : ℝ) / Dw0Nat = 0 := by simp
    rw [hqPhase_eq]; dsimp only [quatZVal, quatNormSq]
    rw [← hwC_re, hneg_im, h0, zero_pow (by decide), add_zero, add_zero, neg_sq]; exact hsq
  have h_le_cap_bits : ∀ n : ℕ, n ≤ 2 ^ (10 * B + 40) → n.bits.length ≤ 10 * B + 41 := by
    intro n hn
    exact bits_len_le_of_lt n (10 * B + 41) (hn.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hW_le_pow40 : 2 ^ (4 * B + 15) ≤ 2 ^ (10 * B + 40) := Nat.pow_le_pow_right (by decide) (by omega)
  have hqPhase_bits : quatZBitsOk (10 * B + 41, (approxToSu2PairP ((a00, a01), (a10, a11))).1) = true := by
    rw [hqPhase_eq]
    have h0 : (0 : ℤ).natAbs.bits.length ≤ 10 * B + 41 := by simp
    have h1 := h_le_cap_bits _ (hw1_b.trans hW_le_pow40)
    have h2 : (-sw).natAbs.bits.length ≤ 10 * B + 41 := by
      rw [Int.natAbs_neg]; exact h_le_cap_bits _ (hw2_b.trans hW_le_pow40)
    have h3 := h_le_cap_bits _ (hDw0_b.trans hW_le_pow40)
    simp only [quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨h1, h0⟩, h0⟩, h2⟩, h3⟩
  have hqPhase_00 : (quatMat (quatZVal (approxToSu2PairP ((a00, a01), (a10, a11))).1)) 0 0 = wC := by
    apply Complex.ext
    · rw [hqPhase_eq]
      simp only [quatMat, quatZVal, Matrix.of_apply, Matrix.cons_val_zero, Complex.sub_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, hwC_re]; ring
    · rw [hqPhase_eq]
      simp only [quatMat, quatZVal, Matrix.of_apply, Matrix.cons_val_zero, Complex.sub_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.I_re, mul_zero, add_zero, zero_sub, hwC_im]; push_cast; ring
  obtain ⟨hwC_mul_star, hstar_norm, U_su, hU_su_mat, hV_Usu_err, hqsu_norm, hqsu_mat, hqsu_coords⟩ :=
    approxToSu2PairP_phase_part M hM_unit wC hwC_norm δ hwC_sq_det
  have hm0 := approxToSu2PairP_m0_part B δ hδ_pos hδ_lt_100 M U_su.1 wC hwC_norm hstar_norm
    a00 a01 a10 a11 hM_err (fun i j => hU_su_mat ▸ hV_Usu_err i j) cw sw Dw0Nat hDw0_nat_pos
    mw0 mx0 my0 mz0 hmw0_def hmx0_def hmy0_def hmz0_def
    hwC_re hwC_im (suToQuat U_su) hqsu_norm (hU_su_mat ▸ hqsu_mat)
  dsimp only at hm0
  obtain ⟨hS_pos, hv_err, hr_sc_err, hr_sc_ge_half, hr_sc_pos⟩ := hm0
  have ha_nat_P1 : ∀ z ∈ [a00, a01, a10, a11], z.1.natAbs ≤ 2 ^ (B + 1) ∧ z.2.natAbs ≤ 2 ^ (B + 1) := by
    intro z hz; exact ⟨(ha_b4 z hz).1.trans (nat_pow_add_one_le_succ B), (ha_b4 z hz).2.trans (nat_pow_add_one_le_succ B)⟩
  have hm0_b := approxToSu2PairP_m0_bounds B cw sw hw1_b hw2_b a00 a01 a10 a11 ha_nat_P1
    mw0 mx0 my0 mz0 hmw0_def hmx0_def hmy0_def hmz0_def
  have hp := approxToSu2PairP_proj_part B hB102 δ hδ_eq hδ_pos Dw0Nat hDw0_ge_4B3
    mw0 mx0 my0 mz0 hm0_b
    ((Dw0Nat : ℝ) * (2 : ℝ) ^ B) _ rfl hS_pos hr_sc_err hr_sc_ge_half hr_sc_pos
    (suToQuat U_su) hqsu_coords hv_err rfl
  have hqU0_eq : (approxToSu2PairP ((a00, a01), (a10, a11))).2 =
      approxProj3 ((mw0, mx0), (my0, mz0)) := by
    change (let w := approxWNum ((a00, a01), (a10, a11)); approxProj3 (approxM0Vec w ((a00, a01), (a10, a11)))) = _
    rw [← hw_eq, hw_tri]
    dsimp only
    rw [← hv_eq]
  rw [← hqU0_eq] at hp
  obtain ⟨hqU0_D, hqU0_norm, hqU0_bits, he_w, he_x, he_y, he_z⟩ := hp
  refine ⟨hqPhase_D, hqU0_D, hqPhase_norm, hqU0_norm, hqPhase_bits, hqU0_bits, hqU0_norm, ?_⟩
  intro i j
  rw [hqPhase_00]
  have hM_eq_smul : M = wC • (star wC • M) := by
    rw [smul_smul, hwC_mul_star, one_smul]
  rw [show (wC • quatMat (quatZVal (approxToSu2PairP ((a00, a01), (a10, a11))).2) - toFin2 U) i j =
      wC * (quatMat (quatZVal (approxToSu2PairP ((a00, a01), (a10, a11))).2) i j - (star wC • M) i j) by
    change wC * quatMat _ i j - toFin2 U i j = wC * (quatMat _ i j - (star wC • M) i j)
    conv_lhs => rw [← hM_eq, hM_eq_smul]
    change wC * quatMat _ i j - wC * (star wC • M) i j = wC * (quatMat _ i j - (star wC • M) i j)
    ring]
  rw [norm_mul, hwC_norm, one_mul]
  have hmat_err : ‖quatMat (quatZVal (approxToSu2PairP ((a00, a01), (a10, a11))).2) i j - U_su.1 i j‖ ≤ 182 * δ := by
    rw [hU_su_mat, ← hqsu_mat]
    exact (quatMat_sub_entry_bound _ (suToQuat U_su) (91 * δ) he_w he_x he_y he_z i j).trans_eq (by ring)
  have htot : ‖quatMat (quatZVal (approxToSu2PairP ((a00, a01), (a10, a11))).2) i j - (star wC • M) i j‖ ≤ 196 * δ := by
    calc ‖quatMat (quatZVal _) i j - (star wC • M) i j‖
        = ‖(quatMat (quatZVal _) i j - U_su.1 i j) + (U_su.1 i j - (star wC • M) i j)‖ := by ring_nf
      _ ≤ ‖quatMat (quatZVal _) i j - U_su.1 i j‖ + ‖U_su.1 i j - (star wC • M) i j‖ := norm_add_le _ _
      _ ≤ 182 * δ + 14 * δ := add_le_add hmat_err (by rw [norm_sub_rev, hU_su_mat]; exact hV_Usu_err i j)
      _ = 196 * δ := by ring
  have hfin : 196 * δ < (1 / 2 : ℝ) ^ (k + 12) := by
    have hpow : δ ≤ (1 / 2 : ℝ) ^ (k + 20) := hδ_eq ▸ pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h1 : (1 / 2 : ℝ) ^ (k + 12) = 256 * (1 / 2 : ℝ) ^ (k + 20) := by
      rw [show k + 20 = (k + 12) + 8 by omega, pow_add]; norm_num; ring
    have hpos20 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 20) := pow_pos (by norm_num) _
    have hlt : 196 * (1 / 2 : ℝ) ^ (k + 20) < 256 * (1 / 2 : ℝ) ^ (k + 20) :=
      mul_lt_mul_of_pos_right (by norm_num) hpos20
    have hle : 196 * δ ≤ 196 * (1 / 2 : ℝ) ^ (k + 20) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    exact (hle.trans_lt hlt).trans_eq h1.symm
  exact htot.trans_lt hfin



lemma toFin2_eq_submatrix (U : Matrix (Qubits 1) (Qubits 1) ℂ) :
    toFin2 U = U.submatrix (fun (r : Fin 2) (_ : Fin 1) => r == 1) (fun (c : Fin 2) (_ : Fin 1) => c == 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end GL2QFT_SK_U2_Helper

theorem solution :
    let qnorm : (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) → ℝ := fun q =>
      ((q.1.1.1 : ℝ) / q.2) ^ 2 + ((q.1.1.2 : ℝ) / q.2) ^ 2 +
      ((q.1.2.1 : ℝ) / q.2) ^ 2 + ((q.1.2.2 : ℝ) / q.2) ^ 2
    let qmat : (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) → Matrix (Fin 2) (Fin 2) ℂ := fun q =>
      !![(((q.1.1.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.2.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I,
         -(((q.1.2.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.1.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I;
         (((q.1.2.1 : ℝ) / q.2 : ℝ) : ℂ) - (((q.1.1.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I,
         (((q.1.1.1 : ℝ) / q.2 : ℝ) : ℂ) + (((q.1.2.2 : ℝ) / q.2 : ℝ) : ℂ) * Complex.I]
    ∃ f : ((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ)) →
        (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ) × (((ℤ × ℤ) × (ℤ × ℤ)) × ℕ),
      OAI.MetricKMedian.Binary.Automatic.Poly f ∧
      (∀ ap, (f ap).1.1.1.2 = 0 ∧ (f ap).1.1.2.1 = 0) ∧
      (∀ (U : Matrix (Qubits 1) (Qubits 1) ℂ),
        U ∈ Matrix.unitaryGroup (Qubits 1) ℂ →
        ∀ (k : ℕ) (a : Qubits 1 → Qubits 1 → ℤ × ℤ),
          (∀ i j, ‖U i j - dyadicC (4 * k + 102) (a i j)‖ ≤ (1 / 2 : ℝ) ^ (4 * k + 102)) →
          let B : ℕ := 4 * k + 102
          let ap := ((a (fun _ => false) (fun _ => false), a (fun _ => false) (fun _ => true)),
                     (a (fun _ => true) (fun _ => false), a (fun _ => true) (fun _ => true)))
          let qp := f ap
          0 < qp.1.2 ∧ 0 < qp.2.2 ∧
          qnorm qp.1 = 1 ∧ qnorm qp.2 = 1 ∧
          (qp.1.1.1.1.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.1.1.1.2.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.1.1.2.1.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.1.1.2.2.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.1.2.bits.length ≤ 10 * B + 41) ∧
          (qp.2.1.1.1.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.2.1.1.2.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.2.1.2.1.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.2.1.2.2.natAbs.bits.length ≤ 10 * B + 41 ∧
           qp.2.2.bits.length ≤ 10 * B + 41) ∧
          ∀ i j : Fin 2,
            ‖((((qmat qp.1) 0 0) • qmat qp.2 : Matrix (Fin 2) (Fin 2) ℂ) -
              (U.submatrix (fun (r : Fin 2) (_ : Fin 1) => r == 1) (fun (c : Fin 2) (_ : Fin 1) => c == 1))) i j‖ <
              (1 / 2 : ℝ) ^ (k + 12)) := by
  classical
  dsimp only
  refine ⟨GL2QFT_SK_U2_Helper.approxToSu2PairP, GL2QFT_SK_U2_Helper.approxToSu2PairP_poly, ?_, ?_⟩
  · intro ap; exact ⟨rfl, rfl⟩
  · intro U hU k a ha_err
    have hle_all : ∀ i j, (a i j).1.natAbs ≤ 2 ^ (4 * k + 102) + 1 ∧ (a i j).2.natAbs ≤ 2 ^ (4 * k + 102) + 1 :=
      fun i j => GL2QFT_SK_U2_Helper.natAbs_le_of_dyadic_err
        (GL2QFT_SK_U2_Helper.unitary_entry_norm_le_one U hU i j) (ha_err i j)
    obtain ⟨h1, h2, h3, h4, h5, h6, _, h7⟩ :=
      GL2QFT_SK_U2_Helper.approxToSu2PairP_core U hU k a ha_err hle_all
    simp only [GL2QFT_SK_U2_Helper.quatZBitsOk, Bool.and_eq_true, decide_eq_true_eq] at h5 h6
    refine ⟨h1, h2, h3, h4,
      ⟨h5.1.1.1.1, h5.1.1.1.2, h5.1.1.2, h5.1.2, h5.2⟩,
      ⟨h6.1.1.1.1, h6.1.1.1.2, h6.1.1.2, h6.1.2, h6.2⟩, ?_⟩
    intro i j
    rw [← GL2QFT_SK_U2_Helper.toFin2_eq_submatrix]
    exact h7 i j
