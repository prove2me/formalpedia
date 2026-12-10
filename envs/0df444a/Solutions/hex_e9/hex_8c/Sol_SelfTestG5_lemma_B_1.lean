-- Prove2me | solution 1 for SelfTestG5.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T22:48:32.395714+00:00
-- url     : https://prove2.me/submissions/5a00f2f5-c635-44de-825b-25b9d4148ca4

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit

open Matrix
open scoped Kronecker
open Matrix
open scoped Kronecker ComplexOrder
namespace SelfTestG5

/-- Projections summing to the identity are mutually orthogonal. -/
theorem b1_pvm_orth {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (P : κ → Matrix n n ℂ) (hH : ∀ a, (P a)ᴴ = P a) (hI : ∀ a, P a * P a = P a)
    (hS : ∑ a, P a = 1) (a b : κ) (hab : a ≠ b) : P b * P a = 0 := by
  have hsum : ∑ c, (P c * P a)ᴴ * (P c * P a) = (P a)ᴴ * P a := by
    have : ∀ c, (P c * P a)ᴴ * (P c * P a) = P a * P c * P a := by
      intro c
      rw [conjTranspose_mul, hH, hH, mul_assoc (P a), ← mul_assoc (P c), hI, mul_assoc]
    simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, hS, mul_one, hH]
  have hXa : (P a * P a)ᴴ * (P a * P a) = P a := by rw [hI, hH, hI]
  have hPa : (P a)ᴴ * P a = P a := by rw [hH, hI]
  have hsplit := Finset.add_sum_erase Finset.univ (fun c => (P c * P a)ᴴ * (P c * P a))
    (Finset.mem_univ a)
  have hzero : ∑ c ∈ Finset.univ.erase a, (P c * P a)ᴴ * (P c * P a) = 0 := by
    have h := hsplit.trans hsum
    rw [hXa, hPa] at h
    exact add_eq_left.mp h
  have htr := congrArg Matrix.trace hzero
  rw [Matrix.trace_sum, Matrix.trace_zero] at htr
  have hnn : ∀ c ∈ Finset.univ.erase a, 0 ≤ ((P c * P a)ᴴ * (P c * P a)).trace :=
    fun c _ => (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htr b (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp this

section nm


/-- `‖w‖²`. -/
noncomputable def b1Nm {N : Type} [Fintype N] (w : N → ℂ) : ℝ := ∑ i, ‖w i‖ ^ 2

theorem b1_vnorm_sq {N : Type} [Fintype N] (w : N → ℂ) : vnorm w ^ 2 = b1Nm w := by
  unfold vnorm b1Nm
  exact Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))

theorem b1_nm_nonneg {N : Type} [Fintype N] (w : N → ℂ) : 0 ≤ b1Nm w := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem b1_nm_eq {N : Type} [Fintype N] (w : N → ℂ) : (b1Nm w : ℂ) = star w ⬝ᵥ w := by
  unfold b1Nm dotProduct
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.star_apply, ← Complex.conj_mul']; rfl

theorem b1_nm_add_le {N : Type} [Fintype N] (x y : N → ℂ) : b1Nm (x + y) ≤ 2 * b1Nm x + 2 * b1Nm y := by
  unfold b1Nm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h1 := norm_add_le (x i) (y i)
  have h2 := norm_nonneg (x i + y i)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖), norm_nonneg (x i), norm_nonneg (y i)]

theorem b1_nm_mulVec {N : Type} [Fintype N] (M : Matrix N N ℂ) (w : N → ℂ) :
    (b1Nm (M *ᵥ w) : ℂ) = star w ⬝ᵥ ((Mᴴ * M) *ᵥ w) := by
  rw [b1_nm_eq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- Pythagoras for an orthogonal family of projections. -/
theorem b1_pyth {N : Type} [Fintype N] {κ : Type} [Fintype κ] [DecidableEq κ] (J : κ → Matrix N N ℂ)
    (hJ : ∀ k l, (J k)ᴴ * J l = if k = l then J k else 0) (c : κ → ℂ) (w : N → ℂ) :
    b1Nm ((∑ k, c k • J k) *ᵥ w) = ∑ k, ‖c k‖ ^ 2 * b1Nm (J k *ᵥ w) := by
  apply Complex.ofReal_injective
  rw [b1_nm_mulVec]
  push_cast
  have hM : (∑ k, c k • J k)ᴴ * (∑ k, c k • J k) = ∑ k, ((‖c k‖ ^ 2 : ℝ) : ℂ) • J k := by
    rw [conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [conjTranspose_smul, smul_mul_smul_comm, hJ, if_pos rfl, Complex.ofReal_pow,
        ← Complex.conj_mul']
      rfl
    · intro l _ hl
      rw [conjTranspose_smul, smul_mul_smul_comm, hJ, if_neg (Ne.symm hl), smul_zero]
    · simp
  rw [hM, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [b1_nm_mulVec, hJ, if_pos rfl, smul_mulVec, dotProduct_smul, smul_eq_mul]
  push_cast; ring

end nm

section concrete

theorem b1_joint_mul {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (X X' : Matrix ιA ιA ℂ) (Y Y' : Matrix ιB ιB ℂ) :
    jointOp (ιE := ιE) X Y * jointOp X' Y' = jointOp (X * X') (Y * Y') := by
  unfold jointOp
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one]

theorem b1_joint_ct {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    (jointOp (ιE := ιE) X Y)ᴴ = jointOp Xᴴ Yᴴ := by
  unfold jointOp
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]

theorem b1_joint_sum {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (X : Fin 5 → Matrix ιA ιA ℂ) (Y : Fin 5 → Matrix ιB ιB ℂ)
    (α β : Fin 5 → ℂ) :
    jointOp (ιE := ιE) (∑ a, α a • X a) (∑ b, β b • Y b) =
      ∑ p : Fin 5 × Fin 5, (α p.1 * β p.2) • jointOp (X p.1) (Y p.2) := by
  unfold jointOp
  ext i j
  simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

/-- The joint projector `A_{x a} ⊗ B_{y b} ⊗ I`. -/
noncomputable def b1J {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (x : Fin 4) (y : Fin 3) (p : Fin 5 × Fin 5) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ :=
  jointOp (A x p.1) (B y p.2)

/-- `Σ_{a,b} f(a,b) A_{xa} ⊗ B_{yb}`. -/
noncomputable def b1E {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (x : Fin 4) (y : Fin 3) (f : Fin 5 → Fin 5 → ℂ) : Matrix ((ιA × ιB) × ιE) ((ιA × ιB) × ιE) ℂ :=
  ∑ p : Fin 5 × Fin 5, f p.1 p.2 • b1J (ιE := ιE) A B x y p

theorem b1_hJ {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (x : Fin 4) (y : Fin 3) (p q : Fin 5 × Fin 5) :
    (b1J (ιE := ιE) A B x y p)ᴴ * b1J A B x y q = if p = q then b1J A B x y p else 0 := by
  unfold b1J
  rw [b1_joint_ct, b1_joint_mul, (hA.1 x p.1).1.eq, (hB.1 y p.2).1.eq]
  split_ifs with h
  · subst h; rw [(hA.1 x p.1).2, (hB.1 y p.2).2]
  · by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
      have hB0 := b1_pvm_orth (B y) (fun b => (hB.1 y b).1.eq) (fun b => (hB.1 y b).2) (hB.2 y)
        q.2 p.2 (Ne.symm h2)
      rw [hB0]; unfold jointOp; simp
    · have hA0 := b1_pvm_orth (A x) (fun a => (hA.1 x a).1.eq) (fun a => (hA.1 x a).2) (hA.2 x)
        q.1 p.1 (Ne.symm h1)
      rw [hA0]; unfold jointOp; simp

theorem b1_E_mix {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (x : Fin 4) (y : Fin 3) (α β γ δ : Fin 5 → ℂ) :
    jointOp (ιE := ιE) (∑ a, α a • A x a) (∑ b, β b • B y b) -
        jointOp (∑ a, γ a • A x a) (∑ b, δ b • B y b) =
      b1E A B x y (fun a b => α a * β b - γ a * δ b) := by
  rw [b1_joint_sum, b1_joint_sum, ← Finset.sum_sub_distrib]
  unfold b1E b1J
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [sub_smul]

theorem b1_nm_E {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (x : Fin 4) (y : Fin 3) (f : Fin 5 → Fin 5 → ℂ)
    (w : (ιA × ιB) × ιE → ℂ) :
    b1Nm (b1E A B x y f *ᵥ w) = ∑ p : Fin 5 × Fin 5, ‖f p.1 p.2‖ ^ 2 * b1Nm (b1J A B x y p *ᵥ w) :=
  b1_pyth (b1J A B x y) (b1_hJ A B hA hB x y) (fun p => f p.1 p.2) w

theorem b1_sum5 {M : Type} [AddCommMonoid M] [Module ℂ M] (c : Fin 5 → ℂ) (X : Fin 5 → M) :
    ∑ a, c a • X a = c 0 • X 0 + c 1 • X 1 + c 2 • X 2 + c 3 • X 3 + c 4 • X 4 := by
  rw [Fin.sum_univ_five]

end concrete

section table

def b1cU : Fin 5 → ℂ := ![1, 1, 0, 0, 0]
def b1cW : Fin 5 → ℂ := ![0, 0, 1, 1, 0]
def b1c4 : Fin 5 → ℂ := ![0, 0, 0, 0, 1]
def b1cV : Fin 5 → ℂ := ![0, 1, 1, 0, 0]
def b1cT : Fin 5 → ℂ := ![0, 0, 0, 1, 1]
def b1c10 : Fin 5 → ℂ := ![1, 0, 0, 0, 0]
def b1e1 : Fin 5 → ℂ := ![0, 1, 0, 0, 0]
def b1e2 : Fin 5 → ℂ := ![0, 0, 1, 0, 0]
def b1e3 : Fin 5 → ℂ := ![0, 0, 0, 1, 0]
def b1c1 : Fin 5 → ℂ := ![1, 1, 1, 1, 1]
def b1cz : Fin 5 → ℂ := ![0, 0, 0, 0, 0]

theorem b1_wip (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = (Real.sqrt (aliceRaw x a ⬝ᵥ aliceRaw x a))⁻¹ *
      (Real.sqrt (bobRaw y b ⬝ᵥ bobRaw y b))⁻¹ * (aliceRaw x a ⬝ᵥ (Dmat *ᵥ bobRaw y b)) := by
  simp only [wip, u, v, normalize, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem b1_lose_of_raw {x : Fin 4} {y : Fin 3} {a b : Fin 5}
    (h : aliceRaw x a ⬝ᵥ (Dmat *ᵥ bobRaw y b) = 0) : ¬ win x y a b := by
  unfold win; rw [b1_wip, h, mul_zero]; simp

/-- Coefficient of the `(x, y) = (0, 0)` loss terms. -/
noncomputable def b1w00 (a b : Fin 5) : ℝ :=
  2 * ‖b1cU a * b1c1 b - b1c1 a * b1cU b‖ ^ 2 + 2 * ‖b1cW a * b1c1 b - b1c1 a * b1cW b‖ ^ 2 +
    ‖b1c4 a * b1c1 b - b1c1 a * b1c4 b‖ ^ 2

/-- Coefficient of the `(x, y) = (1, 0)` loss terms. -/
noncomputable def b1w10 (a b : Fin 5) : ℝ :=
  2 * (‖b1cV a * b1cU b - b1c1 a * b1c10 b‖ ^ 2 + ‖b1cT a * b1cU b - b1c1 a * b1e1 b‖ ^ 2 +
    ‖b1cV a * b1cW b - b1c1 a * b1e2 b‖ ^ 2 + ‖b1cT a * b1cW b - b1c1 a * b1e3 b‖ ^ 2 +
    ‖b1c10 a * b1cU b - b1cz a * b1cz b‖ ^ 2 + ‖b1c10 a * b1cW b - b1cz a * b1cz b‖ ^ 2)

theorem b1_w00_cases (a b : Fin 5) : b1w00 a b = 0 ∨ (¬ win 0 0 a b ∧ b1w00 a b ≤ 4) := by
  fin_cases a <;> fin_cases b <;>
    first
    | (left; norm_num [b1w00, b1cU, b1cW, b1c4, b1c1]; done)
    | (right; exact ⟨b1_lose_of_raw (by
          simp [aliceRaw, bobRaw, e5, emb5, Dmat, dotProduct, Fin.sum_univ_five, mulVec,
            Pi.single_apply]),
        by norm_num [b1w00, b1cU, b1cW, b1c4, b1c1]⟩)

theorem b1_w10_cases (a b : Fin 5) : b1w10 a b = 0 ∨ (¬ win 1 0 a b ∧ b1w10 a b ≤ 4) := by
  fin_cases a <;> fin_cases b <;>
    first
    | (left; norm_num [b1w10, b1cU, b1cW, b1cV, b1cT, b1c10, b1e1, b1e2, b1e3, b1c1, b1cz]; done)
    | (right; exact ⟨b1_lose_of_raw (by
          simp [aliceRaw, bobRaw, e5, emb5, Dmat, dotProduct, Fin.sum_univ_five, mulVec,
            Pi.single_apply, c0v, c1v, hv, hpv, d0v, d1v, kv, kpv]),
        by norm_num [b1w10, b1cU, b1cW, b1cV, b1cT, b1c10, b1e1, b1e2, b1e3, b1c1, b1cz]⟩)

end table

section mainproof

theorem b1_split {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (V U : Matrix ιA ιA ℂ) (P Q : Matrix ιB ιB ℂ) (Ω : (ιA × ιB) × ιE → ℂ) :
    (aliceOp (ιE := ιE) (V * U) - bobOp Q) *ᵥ Ω =
      aliceOp V *ᵥ ((aliceOp U - bobOp P) *ᵥ Ω) + (aliceOp V * bobOp P - bobOp Q) *ᵥ Ω := by
  have h : aliceOp (ιB := ιB) (ιE := ιE) (V * U) = aliceOp V * aliceOp U := by
    show jointOp (V * U) 1 = jointOp V 1 * jointOp U 1
    rw [b1_joint_mul, mul_one]
  rw [mulVec_mulVec, ← add_mulVec, h, mul_sub]
  congr 1
  abel

theorem b1_split0 {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (V U : Matrix ιA ιA ℂ) (P : Matrix ιB ιB ℂ) (Ω : (ιA × ιB) × ιE → ℂ) :
    aliceOp (ιB := ιB) (ιE := ιE) (V * U) *ᵥ Ω =
      aliceOp V *ᵥ ((aliceOp U - bobOp P) *ᵥ Ω) + (aliceOp V * bobOp P) *ᵥ Ω := by
  have := b1_split (ιE := ιE) V U P 0 Ω
  have h0 : bobOp (ιA := ιA) (ιE := ιE) (0 : Matrix ιB ιB ℂ) = 0 := by
    unfold bobOp; simp
  rw [h0, sub_zero, sub_zero] at this
  exact this

/-- Three orthogonal pieces of the identity (Alice question `1`) recover the full norm. -/
theorem b1_group3 {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (X : (ιA × ιB) × ιE → ℂ) :
    b1Nm (aliceOp (ιB := ιB) (ιE := ιE) (opV A) *ᵥ X) + b1Nm (aliceOp (ιB := ιB) (ιE := ιE) (opT A) *ᵥ X) +
      b1Nm (aliceOp (ιB := ιB) (ιE := ιE) (A 1 0) *ᵥ X) = b1Nm X := by
  have h1B : (1 : Matrix ιB ιB ℂ) = ∑ b, b1c1 b • B 0 b := by
    rw [← hB.2 0]; exact Finset.sum_congr rfl (fun b _ => by fin_cases b <;> simp [b1c1])
  have hrep : ∀ c : Fin 5 → ℂ, aliceOp (ιB := ιB) (ιE := ιE) (∑ a, c a • A 1 a) =
      b1E A B 1 0 (fun a b => c a * b1c1 b) := by
    intro c
    show jointOp _ 1 = _
    rw [h1B, b1_joint_sum]; rfl
  have hV : opV A = ∑ a, b1cV a • A 1 a := by rw [b1_sum5]; simp [opV, b1cV]
  have hT : opT A = ∑ a, b1cT a • A 1 a := by rw [b1_sum5]; simp [opT, b1cT]
  have h10 : A 1 0 = ∑ a, b1c10 a • A 1 a := by rw [b1_sum5]; simp [b1c10]
  have hX : X = b1E (ιE := ιE) A B 1 0 (fun a b => b1c1 a * b1c1 b) *ᵥ X := by
    rw [← hrep]
    have : ∑ a, b1c1 a • A 1 a = 1 := by
      rw [← hA.2 1]; exact Finset.sum_congr rfl (fun a _ => by fin_cases a <;> simp [b1c1])
    rw [this]
    show X = jointOp 1 1 *ᵥ X
    unfold jointOp; simp
  rw [hV, hT, h10, hrep, hrep, hrep, b1_nm_E A B hA hB, b1_nm_E A B hA hB, b1_nm_E A B hA hB]
  conv_rhs => rw [hX, b1_nm_E A B hA hB]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← add_mul, ← add_mul]
  congr 1
  obtain ⟨a, b⟩ := p
  fin_cases a <;> fin_cases b <;> norm_num [b1cV, b1cT, b1c10, b1c1]

end mainproof

section final

theorem b1_op_E {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (x : Fin 4) (y : Fin 3) (α β γ δ : Fin 5 → ℂ) (X X' : Matrix ιA ιA ℂ) (Y Y' : Matrix ιB ιB ℂ)
    (hX : X = ∑ a, α a • A x a) (hY : Y = ∑ b, β b • B y b)
    (hX' : X' = ∑ a, γ a • A x a) (hY' : Y' = ∑ b, δ b • B y b) :
    jointOp (ιE := ιE) X Y - jointOp X' Y' = b1E A B x y (fun a b => α a * β b - γ a * δ b) := by
  subst hX hY hX' hY'; exact b1_E_mix A B x y α β γ δ

theorem b1_ab {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    aliceOp (ιE := ιE) X * bobOp Y = jointOp X Y := by
  show jointOp X 1 * jointOp 1 Y = _
  rw [b1_joint_mul, mul_one, one_mul]

theorem b1_joint00 {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] : jointOp (ιE := ιE) (0 : Matrix ιA ιA ℂ) (0 : Matrix ιB ιB ℂ) = 0 := by
  unfold jointOp; simp

open Classical in
theorem b1_loss_ge {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (Ω : (ιA × ιB) × ιE → ℂ) :
    (∑ p : Fin 5 × Fin 5, if win 0 0 p.1 p.2 then 0 else b1Nm (b1J A B 0 0 p *ᵥ Ω)) +
      (∑ p : Fin 5 × Fin 5, if win 1 0 p.1 p.2 then 0 else b1Nm (b1J A B 1 0 p *ᵥ Ω)) ≤
      lossSum A B Ω := by
  have hT : ∀ x y, 0 ≤ ∑ a, ∑ b, (if win x y a b then (0 : ℝ) else
      vnorm (jointOp (A x a) (B y b) *ᵥ Ω) ^ 2) :=
    fun x y => Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => by
      split_ifs; exacts [le_refl _, sq_nonneg _]))
  have e : ∀ x y, (∑ p : Fin 5 × Fin 5, if win x y p.1 p.2 then 0 else b1Nm (b1J A B x y p *ᵥ Ω)) =
      ∑ a, ∑ b, (if win x y a b then (0 : ℝ) else vnorm (jointOp (A x a) (B y b) *ᵥ Ω) ^ 2) := by
    intro x y
    rw [Fintype.sum_prod_type]
    simp only [b1J, b1_vnorm_sq]
  rw [e, e]
  unfold lossSum
  simp only [Fin.sum_univ_four, Fin.sum_univ_three] at hT ⊢
  linarith [hT 0 1, hT 0 2, hT 1 1, hT 1 2, hT 2 0, hT 2 1, hT 2 2, hT 3 0, hT 3 1, hT 3 2]

open Classical in
theorem b1_w00_le (ℓ : Fin 5 × Fin 5 → ℝ) (hℓ : ∀ p, 0 ≤ ℓ p) :
    ∑ p : Fin 5 × Fin 5, b1w00 p.1 p.2 * ℓ p ≤
      4 * ∑ p : Fin 5 × Fin 5, if win 0 0 p.1 p.2 then 0 else ℓ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun p _ => ?_)
  rcases b1_w00_cases p.1 p.2 with h | ⟨hw, h4⟩
  · rw [h, zero_mul]; split_ifs <;> nlinarith [hℓ p]
  · rw [if_neg hw]; nlinarith [hℓ p]

open Classical in
theorem b1_w10_le (ℓ : Fin 5 × Fin 5 → ℝ) (hℓ : ∀ p, 0 ≤ ℓ p) :
    ∑ p : Fin 5 × Fin 5, b1w10 p.1 p.2 * ℓ p ≤
      4 * ∑ p : Fin 5 × Fin 5, if win 1 0 p.1 p.2 then 0 else ℓ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun p _ => ?_)
  rcases b1_w10_cases p.1 p.2 with h | ⟨hw, h4⟩
  · rw [h, zero_mul]; split_ifs <;> nlinarith [hℓ p]
  · rw [if_neg hw]; nlinarith [hℓ p]

theorem b1_main {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιE] [DecidableEq ιE] (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) :
    ∑ i : Fin 5, vnorm ((aliceOp (labelK A i) - bobOp (labelQ B i)) *ᵥ Ω) ^ 2 +
      ∑ j : Fin 2, vnorm (aliceOp (labelL A j) *ᵥ Ω) ^ 2 ≤ 4 * lossSum A B Ω := by
  -- coefficient representations
  have r5A : ∀ (x : Fin 4) (c : Fin 5 → ℂ), ∑ a, c a • A x a =
      c 0 • A x 0 + c 1 • A x 1 + c 2 • A x 2 + c 3 • A x 3 + c 4 • A x 4 := fun x c => b1_sum5 c _
  have r5B : ∀ (y : Fin 3) (c : Fin 5 → ℂ), ∑ b, c b • B y b =
      c 0 • B y 0 + c 1 • B y 1 + c 2 • B y 2 + c 3 • B y 3 + c 4 • B y 4 := fun y c => b1_sum5 c _
  have h1A : ∀ x, (1 : Matrix ιA ιA ℂ) = ∑ a, b1c1 a • A x a := fun x => by
    rw [← hA.2 x]; exact Finset.sum_congr rfl (fun a _ => by fin_cases a <;> simp [b1c1])
  have h1B : ∀ y, (1 : Matrix ιB ιB ℂ) = ∑ b, b1c1 b • B y b := fun y => by
    rw [← hB.2 y]; exact Finset.sum_congr rfl (fun b _ => by fin_cases b <;> simp [b1c1])
  have h0A : (0 : Matrix ιA ιA ℂ) = ∑ a, b1cz a • A 1 a := by rw [r5A]; simp [b1cz]
  have h0B : (0 : Matrix ιB ιB ℂ) = ∑ b, b1cz b • B 0 b := by rw [r5B]; simp [b1cz]
  have hU : opU A = ∑ a, b1cU a • A 0 a := by rw [r5A]; simp [opU, b1cU]
  have hW : opW A = ∑ a, b1cW a • A 0 a := by rw [r5A]; simp [opW, b1cW]
  have hV : opV A = ∑ a, b1cV a • A 1 a := by rw [r5A]; simp [opV, b1cV]
  have hT : opT A = ∑ a, b1cT a • A 1 a := by rw [r5A]; simp [opT, b1cT]
  have h10 : A 1 0 = ∑ a, b1c10 a • A 1 a := by rw [r5A]; simp [b1c10]
  have h04 : A 0 4 = ∑ a, b1c4 a • A 0 a := by rw [r5A]; simp [b1c4]
  have hPU : B 0 0 + B 0 1 = ∑ b, b1cU b • B 0 b := by rw [r5B]; simp [b1cU]
  have hPW : B 0 2 + B 0 3 = ∑ b, b1cW b • B 0 b := by rw [r5B]; simp [b1cW]
  have hB0 : B 0 0 = ∑ b, b1c10 b • B 0 b := by rw [r5B]; simp [b1c10]
  have hB1 : B 0 1 = ∑ b, b1e1 b • B 0 b := by rw [r5B]; simp [b1e1]
  have hB2 : B 0 2 = ∑ b, b1e2 b • B 0 b := by rw [r5B]; simp [b1e2]
  have hB3 : B 0 3 = ∑ b, b1e3 b • B 0 b := by rw [r5B]; simp [b1e3]
  have hB4 : B 0 4 = ∑ b, b1c4 b • B 0 b := by rw [r5B]; simp [b1c4]
  -- the operators as combinations of joint projectors
  have eXU : aliceOp (ιE := ιE) (opU A) - bobOp (B 0 0 + B 0 1) =
      b1E A B 0 0 (fun a b => b1cU a * b1c1 b - b1c1 a * b1cU b) :=
    b1_op_E A B 0 0 _ _ _ _ _ _ _ _ hU (h1B 0) (h1A 0) hPU
  have eXW : aliceOp (ιE := ιE) (opW A) - bobOp (B 0 2 + B 0 3) =
      b1E A B 0 0 (fun a b => b1cW a * b1c1 b - b1c1 a * b1cW b) :=
    b1_op_E A B 0 0 _ _ _ _ _ _ _ _ hW (h1B 0) (h1A 0) hPW
  have eK4 : aliceOp (ιE := ιE) (A 0 4) - bobOp (B 0 4) =
      b1E A B 0 0 (fun a b => b1c4 a * b1c1 b - b1c1 a * b1c4 b) :=
    b1_op_E A B 0 0 _ _ _ _ _ _ _ _ h04 (h1B 0) (h1A 0) hB4
  have eY0 : aliceOp (ιE := ιE) (opV A) * bobOp (B 0 0 + B 0 1) - bobOp (B 0 0) =
      b1E A B 1 0 (fun a b => b1cV a * b1cU b - b1c1 a * b1c10 b) := by
    rw [b1_ab]; exact b1_op_E A B 1 0 _ _ _ _ _ _ _ _ hV hPU (h1A 1) hB0
  have eY1 : aliceOp (ιE := ιE) (opT A) * bobOp (B 0 0 + B 0 1) - bobOp (B 0 1) =
      b1E A B 1 0 (fun a b => b1cT a * b1cU b - b1c1 a * b1e1 b) := by
    rw [b1_ab]; exact b1_op_E A B 1 0 _ _ _ _ _ _ _ _ hT hPU (h1A 1) hB1
  have eY2 : aliceOp (ιE := ιE) (opV A) * bobOp (B 0 2 + B 0 3) - bobOp (B 0 2) =
      b1E A B 1 0 (fun a b => b1cV a * b1cW b - b1c1 a * b1e2 b) := by
    rw [b1_ab]; exact b1_op_E A B 1 0 _ _ _ _ _ _ _ _ hV hPW (h1A 1) hB2
  have eY3 : aliceOp (ιE := ιE) (opT A) * bobOp (B 0 2 + B 0 3) - bobOp (B 0 3) =
      b1E A B 1 0 (fun a b => b1cT a * b1cW b - b1c1 a * b1e3 b) := by
    rw [b1_ab]; exact b1_op_E A B 1 0 _ _ _ _ _ _ _ _ hT hPW (h1A 1) hB3
  have eL0 : aliceOp (ιE := ιE) (A 1 0) * bobOp (B 0 0 + B 0 1) =
      b1E A B 1 0 (fun a b => b1c10 a * b1cU b - b1cz a * b1cz b) := by
    rw [b1_ab, ← b1_op_E A B 1 0 _ _ _ _ _ _ _ _ h10 hPU h0A h0B, b1_joint00, sub_zero]
  have eL1 : aliceOp (ιE := ιE) (A 1 0) * bobOp (B 0 2 + B 0 3) =
      b1E A B 1 0 (fun a b => b1c10 a * b1cW b - b1cz a * b1cz b) := by
    rw [b1_ab, ← b1_op_E A B 1 0 _ _ _ _ _ _ _ _ h10 hPW h0A h0B, b1_joint00, sub_zero]
  -- the decomposition of each term
  have k0 := b1_split (ιE := ιE) (opV A) (opU A) (B 0 0 + B 0 1) (B 0 0) Ω
  have k1 := b1_split (ιE := ιE) (opT A) (opU A) (B 0 0 + B 0 1) (B 0 1) Ω
  have k2 := b1_split (ιE := ιE) (opV A) (opW A) (B 0 2 + B 0 3) (B 0 2) Ω
  have k3 := b1_split (ιE := ιE) (opT A) (opW A) (B 0 2 + B 0 3) (B 0 3) Ω
  have l0 := b1_split0 (ιE := ιE) (A 1 0) (opU A) (B 0 0 + B 0 1) Ω
  have l1 := b1_split0 (ιE := ιE) (A 1 0) (opW A) (B 0 2 + B 0 3) Ω
  have hLHS : ∑ i : Fin 5, vnorm ((aliceOp (labelK A i) - bobOp (labelQ B i)) *ᵥ Ω) ^ 2 +
      ∑ j : Fin 2, vnorm (aliceOp (labelL A j) *ᵥ Ω) ^ 2 =
      b1Nm ((aliceOp (opV A * opU A) - bobOp (B 0 0)) *ᵥ Ω) +
      b1Nm ((aliceOp (opT A * opU A) - bobOp (B 0 1)) *ᵥ Ω) +
      b1Nm ((aliceOp (opV A * opW A) - bobOp (B 0 2)) *ᵥ Ω) +
      b1Nm ((aliceOp (opT A * opW A) - bobOp (B 0 3)) *ᵥ Ω) +
      b1Nm ((aliceOp (A 0 4) - bobOp (B 0 4)) *ᵥ Ω) +
      (b1Nm (aliceOp (A 1 0 * opU A) *ᵥ Ω) + b1Nm (aliceOp (A 1 0 * opW A) *ᵥ Ω)) := by
    simp only [Fin.sum_univ_five, Fin.sum_univ_two, b1_vnorm_sq]
    rfl
  rw [hLHS, k0, k1, k2, k3, l0, l1, eY0, eY1, eY2, eY3, eL0, eL1, eXU, eXW, eK4,
    b1_nm_E A B hA hB 0 0 (fun a b => b1c4 a * b1c1 b - b1c1 a * b1c4 b) Ω]
  generalize hXU : (b1E A B 0 0 (fun a b => b1cU a * b1c1 b - b1c1 a * b1cU b)) *ᵥ Ω = XU
  generalize hXW : (b1E A B 0 0 (fun a b => b1cW a * b1c1 b - b1c1 a * b1cW b)) *ᵥ Ω = XW
  generalize hY0 : (b1E A B 1 0 (fun a b => b1cV a * b1cU b - b1c1 a * b1c10 b)) *ᵥ Ω = Y0
  generalize hY1 : (b1E A B 1 0 (fun a b => b1cT a * b1cU b - b1c1 a * b1e1 b)) *ᵥ Ω = Y1
  generalize hY2 : (b1E A B 1 0 (fun a b => b1cV a * b1cW b - b1c1 a * b1e2 b)) *ᵥ Ω = Y2
  generalize hY3 : (b1E A B 1 0 (fun a b => b1cT a * b1cW b - b1c1 a * b1e3 b)) *ᵥ Ω = Y3
  generalize hYL0 : (b1E A B 1 0 (fun a b => b1c10 a * b1cU b - b1cz a * b1cz b)) *ᵥ Ω = YL0
  generalize hYL1 : (b1E A B 1 0 (fun a b => b1c10 a * b1cW b - b1cz a * b1cz b)) *ᵥ Ω = YL1
  have nXU : b1Nm XU = ∑ p : Fin 5 × Fin 5, ‖b1cU p.1 * b1c1 p.2 - b1c1 p.1 * b1cU p.2‖ ^ 2 * b1Nm (b1J A B 0 0 p *ᵥ Ω) := by
    rw [← hXU, b1_nm_E A B hA hB]
  have nXW : b1Nm XW = ∑ p : Fin 5 × Fin 5, ‖b1cW p.1 * b1c1 p.2 - b1c1 p.1 * b1cW p.2‖ ^ 2 * b1Nm (b1J A B 0 0 p *ᵥ Ω) := by
    rw [← hXW, b1_nm_E A B hA hB]
  have nY0 : b1Nm Y0 = ∑ p : Fin 5 × Fin 5, ‖b1cV p.1 * b1cU p.2 - b1c1 p.1 * b1c10 p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) := by
    rw [← hY0, b1_nm_E A B hA hB]
  have nY1 : b1Nm Y1 = ∑ p : Fin 5 × Fin 5, ‖b1cT p.1 * b1cU p.2 - b1c1 p.1 * b1e1 p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) := by
    rw [← hY1, b1_nm_E A B hA hB]
  have nY2 : b1Nm Y2 = ∑ p : Fin 5 × Fin 5, ‖b1cV p.1 * b1cW p.2 - b1c1 p.1 * b1e2 p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) := by
    rw [← hY2, b1_nm_E A B hA hB]
  have nY3 : b1Nm Y3 = ∑ p : Fin 5 × Fin 5, ‖b1cT p.1 * b1cW p.2 - b1c1 p.1 * b1e3 p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) := by
    rw [← hY3, b1_nm_E A B hA hB]
  have nYL0 : b1Nm YL0 = ∑ p : Fin 5 × Fin 5, ‖b1c10 p.1 * b1cU p.2 - b1cz p.1 * b1cz p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) := by
    rw [← hYL0, b1_nm_E A B hA hB]
  have nYL1 : b1Nm YL1 = ∑ p : Fin 5 × Fin 5, ‖b1c10 p.1 * b1cW p.2 - b1cz p.1 * b1cz p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) := by
    rw [← hYL1, b1_nm_E A B hA hB]
  have a0 := b1_nm_add_le (aliceOp (ιB := ιB) (ιE := ιE) (opV A) *ᵥ XU) Y0
  have a1 := b1_nm_add_le (aliceOp (ιB := ιB) (ιE := ιE) (opT A) *ᵥ XU) Y1
  have a2 := b1_nm_add_le (aliceOp (ιB := ιB) (ιE := ιE) (opV A) *ᵥ XW) Y2
  have a3 := b1_nm_add_le (aliceOp (ιB := ιB) (ιE := ιE) (opT A) *ᵥ XW) Y3
  have a5 := b1_nm_add_le (aliceOp (ιB := ιB) (ιE := ιE) (A 1 0) *ᵥ XU) YL0
  have a6 := b1_nm_add_le (aliceOp (ιB := ιB) (ιE := ιE) (A 1 0) *ᵥ XW) YL1
  have gU := b1_group3 A B hA hB XU
  have gW := b1_group3 A B hA hB XW
  have hw0 := b1_w00_le (fun p => b1Nm (b1J A B 0 0 p *ᵥ Ω)) (fun p => b1_nm_nonneg _)
  have hw1 := b1_w10_le (fun p => b1Nm (b1J A B 1 0 p *ᵥ Ω)) (fun p => b1_nm_nonneg _)
  beta_reduce at hw0 hw1
  have hloss := b1_loss_ge A B Ω
  have e0 : ∑ p : Fin 5 × Fin 5, b1w00 p.1 p.2 * b1Nm (b1J A B 0 0 p *ᵥ Ω) =
      2 * (∑ p : Fin 5 × Fin 5, ‖b1cU p.1 * b1c1 p.2 - b1c1 p.1 * b1cU p.2‖ ^ 2 * b1Nm (b1J A B 0 0 p *ᵥ Ω) + ∑ p : Fin 5 × Fin 5, ‖b1cW p.1 * b1c1 p.2 - b1c1 p.1 * b1cW p.2‖ ^ 2 * b1Nm (b1J A B 0 0 p *ᵥ Ω)) + ∑ p : Fin 5 × Fin 5, ‖b1c4 p.1 * b1c1 p.2 - b1c1 p.1 * b1c4 p.2‖ ^ 2 * b1Nm (b1J A B 0 0 p *ᵥ Ω) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    unfold b1w00; ring
  have e1 : ∑ p : Fin 5 × Fin 5, b1w10 p.1 p.2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) =
      2 * (∑ p : Fin 5 × Fin 5, ‖b1cV p.1 * b1cU p.2 - b1c1 p.1 * b1c10 p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) + ∑ p : Fin 5 × Fin 5, ‖b1cT p.1 * b1cU p.2 - b1c1 p.1 * b1e1 p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) + ∑ p : Fin 5 × Fin 5, ‖b1cV p.1 * b1cW p.2 - b1c1 p.1 * b1e2 p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) + ∑ p : Fin 5 × Fin 5, ‖b1cT p.1 * b1cW p.2 - b1c1 p.1 * b1e3 p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) + ∑ p : Fin 5 × Fin 5, ‖b1c10 p.1 * b1cU p.2 - b1cz p.1 * b1cz p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω) + ∑ p : Fin 5 × Fin 5, ‖b1c10 p.1 * b1cW p.2 - b1cz p.1 * b1cz p.2‖ ^ 2 * b1Nm (b1J A B 1 0 p *ᵥ Ω)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    unfold b1w10; ring
  linarith

end final

end SelfTestG5

open SelfTestG5 in
theorem solution {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (_hΩ : vnorm Ω = 1)
    (δ : ℝ) (_hδ : 0 ≤ δ) (hloss : lossSum A B Ω ≤ δ ^ 2) :
    ∑ i : Fin 5, vnorm ((aliceOp (labelK A i) - bobOp (labelQ B i)) *ᵥ Ω) ^ 2 +
      ∑ j : Fin 2, vnorm (aliceOp (labelL A j) *ᵥ Ω) ^ 2 ≤ 4 * δ ^ 2 := by
  have h := b1_main A B hA hB Ω
  linarith
