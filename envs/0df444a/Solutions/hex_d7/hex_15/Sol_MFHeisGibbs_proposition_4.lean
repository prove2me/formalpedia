-- Prove2me | solution 1 for MFHeisGibbs.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:58:59.955618+00:00
-- url     : https://prove2.me/submissions/8016f222-0d13-4c32-9dee-471705a17dcf

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_a9.hex_95.Thm_DaviesMFHeis_theorem_1_1
import Theorems.hex_76.hex_dc.Thm_DaviesMFHeis_rank_one_zero_weight_presentation
import Theorems.hex_a2.hex_15.Thm_DaviesMFHeis_proposition_3_19
import Theorems.hex_48.hex_66.Thm_DaviesMFHeis_theorem_3_9
import Theorems.hex_11.hex_56.Thm_DaviesMFHeis_observation_3_2
import Theorems.hex_ea.hex_d6.Thm_DaviesMFHeis_theorem_3_5
import Theorems.hex_f9.hex_61.Thm_DaviesMFHeis_observation_3_4
import Theorems.hex_fb.hex_af.Thm_DaviesMFHeis_rank_spectrum_zero_weight
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
import Theorems.hex_b6.hex_31.Thm_MFHeisGibbs_critical_magnetization_coercivity
import Theorems.hex_7c.hex_07.Thm_MFHeisGibbs_magnetization_estimates
import Theorems.hex_c2.hex_9d.Thm_MFHeisGibbs_critical_magnetization_moment_upper
noncomputable section
set_option maxHeartbeats 2400000
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
end HeisenbergPort
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
end Papers.arxiv_2607_21798
end
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
end HeisenbergPort
end
section
section
open Polynomial RCLike
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
theorem IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul (hA : A.IsHermitian) (f : ℝ → ℝ)
    {μ : ℝ} {x : EuclideanSpace 𝕜 n} (hx : toEuclideanLin A x = (μ : 𝕜) • x) :
    toEuclideanLin (cfc f A) x = (f μ : 𝕜) • x := by
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  classical
  set s : Finset ℝ := (finite_real_spectrum (A := A)).toFinset ∪ {μ}
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) ht
  have hcfc : cfc f A = aeval A (q.map (algebraMap ℝ 𝕜)) := by
    rw [aeval_map_algebraMap, ← cfc_polynomial q A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have haeval : toEuclideanLin (aeval A (q.map (algebraMap ℝ 𝕜))) =
      aeval (toEuclideanLin A) (q.map (algebraMap ℝ 𝕜)) :=
    (aeval_algHom_apply (toLinAlgEquiv (EuclideanSpace.basisFun n 𝕜).toBasis) A _).symm
  rw [hcfc, haeval,
    Module.End.aeval_apply_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩]
  rw [← hq μ (by simp [s]), ofReal_eval, eval_map_algebraMap]
end Matrix
end
end
section
section
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1500000 in
theorem IsHermitian.toEuclideanLin_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian)
    (μ : ℝ) :
    toEuclideanLin (eigenspaceProj A μ) =
      (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection := by
  apply hA.eigenvectorBasis.toBasis.ext
  intro i
  let v := hA.eigenvectorBasis i
  have he : toEuclideanLin A v = ((hA.eigenvalues i : ℝ) : 𝕜) • v := by
    ext j
    simpa [v, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hA.mulVec_eigenvectorBasis i) j
  change toEuclideanLin (eigenspaceProj A μ) v = (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection v
  rw [eigenspaceProj_def]
  rw [hA.toEuclideanLin_cfc_apply_of_apply_eq_smul _ he]
  by_cases h : hA.eigenvalues i = μ
  · have hv : v ∈ Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜) :=
      Module.End.mem_eigenspace_iff.mpr (h ▸ he)
    simpa [h, v] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
  · have hv : v ∈ (Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜))ᗮ := by
      intro w hw
      exact (isSymmetric_toEuclideanLin_iff.mpr hA).orthogonalFamily_eigenspaces
        (show (μ : 𝕜) ≠ (hA.eigenvalues i : 𝕜) from fun heq ↦ h (RCLike.ofReal_injective heq.symm)) ⟨w, hw⟩ ⟨v, Module.End.mem_eigenspace_iff.mpr he⟩
    simpa [h, v] using ((Module.End.eigenspace (toEuclideanLin A) (μ : 𝕜)).starProjection_apply_eq_zero_iff.mpr hv).symm
end PaperLib.Matrix
end
end
section
section
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
lemma anticommutatorOp_def [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) :
    anticommutatorOp A B = A ∘ₗ B + B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma anticommutatorOp_apply [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    anticommutatorOp A B v = A (B v) + B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section CommutatorSemiringAlgebra
namespace QuantumInformation
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
lemma anticommutatorOp_comm (A B : V →ₗ[R] V) :
    anticommutatorOp A B = anticommutatorOp B A := by
  rw [anticommutatorOp_def, anticommutatorOp_def, add_comm]
end QuantumInformation
end CommutatorSemiringAlgebra
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
end QuantumInformation
end CommutatorRingAlgebra
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
@[simp] lemma anticommutatorOp_pauliXOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliZOp i) = 0 := by
  ext ψ x; simp [anticommutatorOp_apply, neg_mul]
@[simp] lemma anticommutatorOp_pauliZOp_pauliXOp_same (i : Fin n) :
    anticommutatorOp (pauliZOp i) (pauliXOp i) = 0 := by
  rw [anticommutatorOp_comm, anticommutatorOp_pauliXOp_pauliZOp_same]
@[simp] lemma anticommutatorOp_pauliXOp_pauliYOp_same (i : Fin n) :
    anticommutatorOp (pauliXOp i) (pauliYOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
@[simp] lemma anticommutatorOp_pauliYOp_pauliZOp_same (i : Fin n) :
    anticommutatorOp (pauliYOp i) (pauliZOp i) = 0 := by
  ext ψ x; cases h : x i <;> simp [anticommutatorOp_apply, h]
private lemma commutatorOp_eq_two_mul_I_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hanti : anticommutatorOp A B = 0) (hcomp : A ∘ₗ B = Complex.I • C) :
    commutatorOp A B = ((2 : ℂ) * Complex.I) • C := by
  rw [commutatorOp_def, eq_neg_of_add_eq_zero_right hanti, sub_neg_eq_add, hcomp, ← two_smul ℂ,
    smul_smul]
end QuantumInformation
end
end
section
section
namespace QuantumInformation
open Matrix
@[simp] private theorem pauliMulPhase_false_false_left (x z : Bool) :
    pauliMulPhase false false x z = 0 := by cases x <;> cases z <;> rfl
@[simp] private theorem pauliMulPhase_zx : pauliMulPhase false true true false = 1 := rfl
@[simp]
lemma pauliNUnitary_zero_false_false {n : ℕ} :
    pauliNUnitary (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 :=
  Subtype.ext pauliNMat_zero_false_false
lemma pauliNUnitary_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNUnitary k₁ x₁ z₁ * pauliNUnitary k₂ x₂ z₂ =
      pauliNUnitary (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) :=
  Subtype.ext (pauliNMat_mul k₁ k₂ x₁ z₁ x₂ z₂)
lemma pauliNUnitary_inv {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z)⁻¹ = pauliNUnitary (-k) x z := by
  apply inv_eq_of_mul_eq_one_left
  rw [pauliNUnitary_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, neg_add_cancel, add_zero, Bool.xor_self,
    pauliNUnitary_zero_false_false]
noncomputable def pauliQubitGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n → Bool) ℂ) where
  carrier := Set.range
    (fun p : ZMod 4 × (Fin n → Bool) × (Fin n → Bool) ↦ pauliNUnitary p.1 p.2.1 p.2.2)
  mul_mem' := by
    rintro _ _ ⟨⟨k₁, x₁, z₁⟩, rfl⟩ ⟨⟨k₂, x₂, z₂⟩, rfl⟩
    exact ⟨(k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i),
      fun i ↦ xor (x₁ i) (x₂ i), fun i ↦ xor (z₁ i) (z₂ i)),
      (pauliNUnitary_mul k₁ k₂ x₁ z₁ x₂ z₂).symm⟩
  one_mem' := ⟨⟨0, fun _ ↦ false, fun _ ↦ false⟩, pauliNUnitary_zero_false_false⟩
  inv_mem' := by
    rintro _ ⟨⟨k, x, z⟩, rfl⟩
    exact ⟨⟨-k, x, z⟩, (pauliNUnitary_inv k x z).symm⟩
@[simp, grind =]
theorem mem_pauliQubitGroup_iff {n : ℕ} {U : Matrix.unitaryGroup (Fin n → Bool) ℂ} :
    U ∈ pauliQubitGroup n ↔ ∃ k : ZMod 4, ∃ x z : Fin n → Bool, U = pauliNUnitary k x z :=
  ⟨fun ⟨⟨k, x, z⟩, h⟩ ↦ ⟨k, x, z, h.symm⟩, fun ⟨k, x, z, h⟩ ↦ ⟨⟨k, x, z⟩, h.symm⟩⟩
end QuantumInformation
end
end
section
section
noncomputable section
open scoped ComplexOrder Kronecker Matrix
namespace QuantumInformation
section PauliStrings
@[simp]
theorem trace_pauliBitMat (x z : Bool) :
    (pauliBitMat x z).trace = if x = false ∧ z = false then 2 else 0 := by
  cases x <;> cases z <;> simp [Matrix.trace, Fin.sum_univ_two]
end PauliStrings
end QuantumInformation
end
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section NormalizedHSInner
variable {ι : Type*} [Fintype ι]
noncomputable def normalizedHSInner (A B : Matrix ι ι ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * (Aᴴ * B).trace
theorem normalizedHSInner_def (A B : Matrix ι ι ℂ) :
    normalizedHSInner A B = (Fintype.card ι : ℂ)⁻¹ * (Aᴴ * B).trace := by
  rfl
@[simp, grind =]
theorem normalizedHSInner_zero_right (A : Matrix ι ι ℂ) :
    normalizedHSInner A 0 = 0 := by
  simp [normalizedHSInner_def]
theorem normalizedHSInner_add_right (A B₁ B₂ : Matrix ι ι ℂ) :
    normalizedHSInner A (B₁ + B₂) = normalizedHSInner A B₁ + normalizedHSInner A B₂ := by
  simp [normalizedHSInner_def, mul_add]
@[simp, grind =]
theorem normalizedHSInner_smul_right (c : ℂ) (A B : Matrix ι ι ℂ) :
    normalizedHSInner A (c • B) = c * normalizedHSInner A B := by
  simp only [normalizedHSInner_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring
theorem normalizedHSInner_sum_right {κ : Type*} (s : Finset κ) (A : Matrix ι ι ℂ)
    (f : κ → Matrix ι ι ℂ) :
    normalizedHSInner A (∑ i ∈ s, f i) = ∑ i ∈ s, normalizedHSInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, normalizedHSInner_add_right, ih]
theorem normalizedHSInner_eq_div_two_pow {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    normalizedHSInner A B = ((2 ^ n : ℂ)⁻¹) * (Aᴴ * B).trace := by
  rw [normalizedHSInner_def]
  congr 2
  simp [Fintype.card_pi]
end NormalizedHSInner
section PauliTraceOrthonormality
lemma trace_pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z).trace =
      if x = (fun _ ↦ false) ∧ z = (fun _ ↦ false) then pauliPhase k * (2 ^ n : ℂ) else 0 := by
  have htrace :
      (pauliNMat k x z).trace =
        pauliPhase k * ∏ i : Fin n, (pauliBitMat (x i) (z i)).trace := by
    simp only [Matrix.trace, Matrix.diag, pauliNMat_def]
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun i b ↦
      pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Fintype.sum_equiv finTwoEquiv.symm
      (fun b ↦ pauliBitMat (x i) (z i) (finTwoEquiv.symm b) (finTwoEquiv.symm b))
      (fun b' ↦ pauliBitMat (x i) (z i) b' b') (fun _ ↦ rfl)
  rw [htrace]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have hex : ∃ i : Fin n, ¬ (x i = false ∧ z i = false) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : Fin n, (pauliBitMat (x j) (z j)).trace) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [trace_pauliBitMat]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hi
    rw [hprod, mul_zero]
private lemma xor_fun_eq_false_iff {n : ℕ} (u v : Fin n → Bool) :
    (fun i ↦ xor (u i) (v i)) = (fun _ ↦ false) ↔ u = v := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; funext i; exact Bool.xor_self _⟩
  have hi := congrFun h i
  cases hu : u i <;> cases hv : v i <;> simp_all
lemma trace_pauliNMat_conjTranspose_mul {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    ((pauliNMat 0 x₁ z₁)ᴴ * pauliNMat 0 x₂ z₂).trace =
      if x₁ = x₂ ∧ z₁ = z₂ then (2 ^ n : ℂ) else 0 := by
  rw [pauliNMat_conjTranspose, neg_zero, pauliNMat_mul, trace_pauliNMat]
  simp only [xor_fun_eq_false_iff]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hz : ∀ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₁ i) (z₁ i) = 0 := fun i ↦
      pauliMulPhase_self _ _
    simp_rw [hz, Finset.sum_const_zero, add_zero, pauliPhase_zero, one_mul]
  · rfl
@[simp]
theorem normalizedHSInner_pauliNMat {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    normalizedHSInner (pauliNMat 0 x₁ z₁) (pauliNMat 0 x₂ z₂) =
      if x₁ = x₂ ∧ z₁ = z₂ then 1 else 0 := by
  rw [normalizedHSInner_eq_div_two_pow, trace_pauliNMat_conjTranspose_mul]
  split_ifs
  · exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))
  · exact mul_zero _
end PauliTraceOrthonormality
section PauliExpansion
noncomputable def pauliNCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) : ℂ :=
  normalizedHSInner (pauliNMat 0 x z) A
theorem pauliNCoeff_def {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff A x z = normalizedHSInner (pauliNMat 0 x z) A := by
  rfl
@[simp, grind =]
lemma pauliNCoeff_zero {n : ℕ} (x z : Fin n → Bool) :
    pauliNCoeff (n := n) 0 x z = 0 := by
  rw [pauliNCoeff_def, normalizedHSInner_zero_right]
@[simp, grind =]
lemma pauliNCoeff_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x z : Fin n → Bool) :
    pauliNCoeff (c • A) x z = c * pauliNCoeff A x z := by
  rw [pauliNCoeff_def, normalizedHSInner_smul_right, pauliNCoeff_def]
lemma pauliNCoeff_sum {n : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x z : Fin n → Bool) :
    pauliNCoeff (∑ i ∈ s, f i) x z = ∑ i ∈ s, pauliNCoeff (f i) x z := by
  rw [pauliNCoeff_def, normalizedHSInner_sum_right]
  rfl
@[simp, grind =]
lemma pauliNCoeff_pauliNMat {n : ℕ} (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNCoeff (pauliNMat 0 x₁ z₁) x₂ z₂ = if x₁ = x₂ ∧ z₁ = z₂ then 1 else 0 := by
  rw [pauliNCoeff_def, normalizedHSInner_pauliNMat]
  by_cases h : x₁ = x₂ ∧ z₁ = z₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬ (x₂ = x₁ ∧ z₂ = z₁) := fun ⟨hx, hz⟩ ↦ h ⟨hx.symm, hz.symm⟩
    simp [h, h']
private lemma sum_pauliNCoeff_smul_pauliNMat {n : ℕ}
    (c : (Fin n → Bool) × (Fin n → Bool) → ℂ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (∑ q : (Fin n → Bool) × (Fin n → Bool),
      pauliNCoeff (c q • pauliNMat 0 q.1 q.2) p.1 p.2) = c p := by
  have hcongr :
      (∑ q : (Fin n → Bool) × (Fin n → Bool),
        pauliNCoeff (c q • pauliNMat 0 q.1 q.2) p.1 p.2) =
        ∑ q : (Fin n → Bool) × (Fin n → Bool), if q = p then c q else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pauliNCoeff_smul, pauliNCoeff_pauliNMat]
    simp only [← Prod.ext_iff]
    split_ifs <;> simp
  rw [hcongr]
  simp
theorem linearIndependent_pauliNMat (n : ℕ) :
    LinearIndependent ℂ
      (fun p : (Fin n → Bool) × (Fin n → Bool) ↦ pauliNMat 0 p.1 p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg q
  have hcoeff := congrArg (fun M ↦ pauliNCoeff M q.1 q.2) hg
  rw [pauliNCoeff_sum, pauliNCoeff_zero, sum_pauliNCoeff_smul_pauliNMat] at hcoeff
  exact hcoeff
private lemma card_pauliIndex_eq_finrank (n : ℕ) :
    Fintype.card ((Fin n → Bool) × (Fin n → Bool)) =
      Module.finrank ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]
noncomputable def pauliNBasis (n : ℕ) :
    Module.Basis ((Fin n → Bool) × (Fin n → Bool)) ℂ
      (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliNMat n)
    (card_pauliIndex_eq_finrank n)
@[simp, grind =]
theorem pauliNBasis_apply (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    pauliNBasis n p = pauliNMat 0 p.1 p.2 := by
  change (basisOfLinearIndependentOfCardEqFinrank (linearIndependent_pauliNMat n)
    (card_pauliIndex_eq_finrank n)) p = pauliNMat 0 p.1 p.2
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]
@[simp, grind =]
theorem pauliNBasis_repr_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    (pauliNBasis n).repr A p = pauliNCoeff A p.1 p.2 := by
  have hrepr := congrArg (fun M ↦ pauliNCoeff M p.1 p.2) ((pauliNBasis n).sum_repr A)
  rw [pauliNCoeff_sum] at hrepr
  simp_rw [pauliNBasis_apply] at hrepr
  rw [sum_pauliNCoeff_smul_pauliNMat] at hrepr
  exact hrepr
end PauliExpansion
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesMissionPort
open DaviesMFHeis MFHeisGibbs Matrix
open scoped InnerProductSpace
theorem kmsNormSq_strict {n : ℕ} (β : ℝ) {X : Op n} (hX : X ≠ 0) : 0 < kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  exact (re_inner_self_pos (𝕜 := ℂ)).mpr hX
theorem lower_minSpec_of_form {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Submodule ℂ (Op n)) {c : ℝ}
    (bound : ∀ X ∈ V, X ≠ 0 → c * kmsNormSq β X ≤ dirichlet β L X) :
    (c : EReal) ≤ minSpecOn L V := by
  apply le_sInf
  rintro _ ⟨z, ⟨X, hx, hn, hz⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have him : (kmsInner β X X).im = 0 := inner_self_im (𝕜 := ℂ) X
  have he : dirichlet β L X = -z.re * kmsNormSq β X := by
    unfold dirichlet
    rw [hz, ← neg_smul]
    change (⟪X, (-z) • X⟫_ℂ).re = _
    rw [inner_smul_right]
    change ((-z) * kmsInner β X X).re = _
    simp [Complex.mul_re, him, kmsNormSq]
  exact (le_of_mul_le_mul_right (he ▸ bound X hx hn) (kmsNormSq_strict β hn))
end DaviesMissionPort
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMFHeis DaviesMissionPort
theorem critical_sector_reduction
    (h : ∃ k > 0, ∀ n : ℕ, 2 ≤ n → ∀ o : ℝ → ℂ,
      let X := Stot n 2 * ∑ s ∈ spins n, o s • Pi n s
      (k / Real.sqrt n) * kmsNormSq 2 X ≤ dirichlet 2 (Lloc 2 n) X) :
    ∃ c > 0, ∀ n : ℕ, 2 ≤ n → ((c / Real.sqrt n : ℝ) : EReal) ≤ gap (Lloc 2 n) := by
  have hb : (0:ℝ) ≤ 2 := by norm_num
  obtain ⟨k,hk,rank⟩ := h
  obtain ⟨a,ha,scalar⟩ := DaviesMFHeis.theorem_3_9.2
  obtain ⟨p,hp,perm⟩ := DaviesMFHeis.theorem_3_5 2 hb
  let c := min a (min k p)
  have hc : 0 < c := lt_min ha (lt_min hk hp)
  refine ⟨c,hc,fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have ht : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
  have ca : c ≤ a := min_le_left _ _
  have ck : c ≤ k := (min_le_right _ _).trans (min_le_left _ _)
  have cp : c ≤ p := (min_le_right _ _).trans (min_le_right _ _)
  rw [(DaviesMFHeis.observation_3_2 2 hb n hn1).2.2,
    (DaviesMFHeis.observation_3_4 2 hb n hn1).2]
  refine le_min (le_min ?_ ?_) ?_
  · have hs := scalar n hn1
    rw [Real.rpow_neg (Nat.cast_nonneg _),← Real.sqrt_eq_rpow,← div_eq_mul_inv] at hs
    exact (EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right ca (Real.sqrt_nonneg _))).trans hs
  · have h1 : ((k / Real.sqrt n : ℝ) : EReal) ≤ minSpecOn (Lloc 2 n) (Asec n 1) := by
      unfold minSpecOn
      rw [DaviesMFHeis.rank_spectrum_zero_weight n 1 2]
      apply lower_minSpec_of_form 2 (Lloc 2 n) (Asec2 n 1 0)
      intro X hX _
      obtain ⟨o,rfl⟩ := DaviesMFHeis.rank_one_zero_weight_presentation n hn1 X hX
      exact rank n hn o
    refine le_iInf fun l => le_iInf fun hl => ?_
    exact (EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right ck (Real.sqrt_nonneg _))).trans
      (h1.trans (DaviesMFHeis.proposition_3_19 2 hb n hn1 1 l le_rfl
        (Finset.mem_Icc.mp hl).1))
  · exact (EReal.coe_le_coe_iff.mpr ((div_le_self hc.le ht).trans cp)).trans
      (lower_minSpec_of_form 2 _ _ fun X hX _ => perm n hn1 X hX)
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
theorem squared_filter (x : ℝ) : ‖fM x‖ ^ 2 = min 1 (Real.exp (-x)) := by
  unfold fM
  split_ifs with hx
  · rw [min_eq_left (Real.one_le_exp_iff.mpr (by linarith))]
    simp
  · rw [min_eq_right (Real.exp_le_one_iff.mpr (by linarith)), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    congr 1
    ring
private theorem pauli_eq_twice {n : ℕ} (i : Fin n) (a : Fin 3) :
    pauliAt i a = (2 : ℂ) • spinAt i a := by
  ext x y
  simp only [pauliAt, spinAt, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp <;> ring
private theorem sig_twice {n : ℕ} (i : Fin n) (a : Fin 3) (ν : ℝ) :
    sig i a ν = (2 : ℂ) • bohrComp (Hn_isHermitian n) (spinAt i a) ν := by
  rw [sig, pauli_eq_twice]
  simp only [bohrComp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro E' _
  apply Finset.sum_congr rfl
  intro E hE
  split_ifs <;> simp
noncomputable def lindbladLinear (n : ℕ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := lindbladOf
  map_add' T U := by
    ext1 X
    simp [lindbladOf, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    ext1 X
    simp [lindbladOf, smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_comm c]
private theorem lindblad_twice_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich ((2 : ℂ) • A)) = (4 : ℂ) • dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, mul_assoc]
  <;> module
theorem LDM_eq_four_smul (β : ℝ) (n : ℕ) : LDM β n = (4 : ℂ) • Lloc β n := by
  classical
  change lindbladLinear n _ = _
  simp only [LD, transD, map_sum, map_smul, sig_twice, lindblad_twice_sandwich,
    squared_filter, Lloc, daviesGen, metropolis, Fintype.sum_prod_type, Finset.smul_sum, bohr]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  exact smul_comm _ _ _
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMFHeis
private theorem eigen_four_iff {n : ℕ} {L : Module.End ℂ (Op n)} {z : ℂ} :
    ((4 : ℂ) • L).HasEigenvalue z ↔ L.HasEigenvalue (z / 4) := by
  constructor
  · intro h
    obtain ⟨X,hX⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_,hX.2⟩
    apply Module.End.mem_eigenspace_iff.mpr
    have h := congrArg ((4 : ℂ)⁻¹ • · : Op n → Op n) hX.apply_eq_smul
    simpa [smul_smul, div_eq_inv_mul] using h
  · intro h
    obtain ⟨X,hX⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_,hX.2⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change (4 : ℂ) • L X = _
    rw [hX.apply_eq_smul, smul_smul]
    congr 1
    ring
private theorem mem_top_eigs {n : ℕ} {L : Module.End ℂ (Op n)} {z : ℂ} :
    z ∈ eigsOn L ⊤ ↔ L.HasEigenvalue z := by
  constructor
  · rintro ⟨X, _, hX, hx⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hx,hX⟩
  · intro h
    obtain ⟨X,hX⟩ := h.exists_hasEigenvector
    exact ⟨X,Submodule.mem_top,hX.2,hX.apply_eq_smul⟩
theorem specGap_four {n : ℕ} (L : Module.End ℂ (Op n)) (h : gap L ≠ ⊤) :
    (specGap ((4 : ℂ) • L) : EReal) = 4 * gap L := by
  classical
  let S : Set ℂ := {z | L.HasEigenvalue z ∧ z ≠ 0}
  have he : eigsOn L ⊤ \ {0} = S := by
    ext x
    simp [S, mem_top_eigs]
  have hf : S.Finite := L.finite_hasEigenvalue.subset (fun _ hx => hx.1)
  have hn : S.Nonempty := by
    by_contra hempty
    apply h
    simp [gap, gapOn, he, Set.not_nonempty_iff_eq_empty.mp hempty]
  obtain ⟨u,hu,hmin⟩ := Set.exists_min_image S (fun z : ℂ => -z.re) hf hn
  have old : gap L = ((-u.re : ℝ) : EReal) := by
    unfold gap gapOn
    rw [he]
    apply IsLeast.csInf_eq
    exact ⟨⟨u,hu,rfl⟩,fun _ ⟨v,hv,heq⟩ => heq ▸ EReal.coe_le_coe_iff.mpr (hmin v hv)⟩
  have new : specGap ((4 : ℂ) • L) = 4 * (-u.re) := by
    unfold specGap
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨4*u, mul_ne_zero (by norm_num) hu.2, eigen_four_iff.mpr ?_, ?_⟩
      · simpa using hu.1
      · simp [Complex.mul_re]
    · rintro r ⟨v,hv,heig,rfl⟩
      have hh := hmin (v/4) ⟨eigen_four_iff.mp heig,div_ne_zero hv (by norm_num)⟩
      simp only [Complex.div_ofNat_re] at hh
      linarith
  rw [new, old]
  norm_cast
end PhaseDiagram
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
theorem transfer_bounds (n : ℕ) (β lo hi : ℝ)
    (hl : (lo:EReal) ≤ gap (Lloc β n)) (hh : gap (Lloc β n) ≤ (hi:EReal)) :
    4*lo ≤ specGap (LDM β n) ∧ specGap (LDM β n) ≤ 4*hi := by
  have htop : gap (Lloc β n) ≠ ⊤ := (hh.trans_lt (EReal.coe_lt_top _)).ne
  have hbot : gap (Lloc β n) ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le hl).ne'
  have h := specGap_four (Lloc β n) htop
  rw [←LDM_eq_four_smul] at h
  rw [←EReal.coe_toReal htop hbot] at h hl hh
  have he : specGap (LDM β n) = 4*(gap (Lloc β n)).toReal := by
    apply EReal.coe_injective
    rw [EReal.coe_mul]
    exact h
  rw [he]
  have hlo := EReal.coe_le_coe_iff.mp hl
  have hhi := EReal.coe_le_coe_iff.mp hh
  constructor <;> linarith
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs DaviesMFHeis
theorem critical_public_gap
    (h : ∃ k > 0, ∀ n : ℕ, 2 ≤ n → ∀ o : ℝ → ℂ,
      let X := Stot n 2 * ∑ s ∈ spins n, o s • Pi n s
      (k / Real.sqrt n) * kmsNormSq 2 X ≤ dirichlet 2 (Lloc 2 n) X) :
    ∃ c > 0, ∀ n : ℕ, 2 ≤ n → c * (n : ℝ)^(-(1/2):ℝ) ≤ specGap (LDM 2 n) := by
  obtain ⟨c,hc,lower⟩ := critical_sector_reduction h
  obtain ⟨b,hb,C,hC,hgap⟩ := DaviesMFHeis.theorem_1_1 2 (by norm_num)
  refine ⟨4*c,by positivity,fun n hn => ?_⟩
  have hu := ((hgap n (by omega)).2.2 rfl).2
  have h := (transfer_bounds n 2 _ _ (lower n hn) hu).1
  rw [Real.rpow_neg (Nat.cast_nonneg _),← Real.sqrt_eq_rpow]
  simpa only [div_eq_mul_inv,mul_assoc] using h
end PhaseDiagram
end
open MFHeisGibbs
theorem solution :
    (∃ c > 0, ∀ n : ℕ, 2 ≤ n → c * (n : ℝ)^(-(1/2):ℝ) ≤ specGap (LDM 2 n)) ∧
    (∃ c > 0, ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      c * (n:ℝ)^(3/2:ℝ) ≤ kmsNormSq 2 (Stot n 2) ∧
      kmsNormSq 2 (Stot n 2) ≤ C * (n:ℝ)^(3/2:ℝ)) := by
  refine ⟨PhaseDiagram.critical_public_gap critical_magnetization_coercivity,
    1/12288, by norm_num, 800, by norm_num, fun n hn => ⟨?_, critical_magnetization_moment_upper n hn⟩⟩
  have h := magnetization_estimates.2.2.2 n hn
  linarith only [h]
