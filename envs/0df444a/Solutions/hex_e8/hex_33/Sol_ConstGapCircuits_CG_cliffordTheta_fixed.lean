-- Prove2me | solution 1 for ConstGapCircuits.CG.cliffordTheta_fixed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:18:25.308127+00:00
-- url     : https://prove2.me/submissions/9c56a51d-963d-4af9-87ba-115df40381b7

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb

open scoped ComplexOrder
namespace ConstGapCircuits.PAULib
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
    ∃ k : Fin 4, pauli p * pauli q = (Complex.I ^ (k : ℕ)) • pauli (pmul p q) := by
  refine ⟨⟨(∑ i, letterPhase (p i) (q i)) % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  rw [pauli_mul, Finset.prod_pow_eq_pow_sum, Complex.I_pow_eq_pow_mod]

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

end ConstGapCircuits.PAULib

namespace ConstGapCircuits.PAULib
open ConstGapCircuits ConstGapCircuits.CG Matrix

theorem closedGenerated_fixed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ : UnitaryRep G) (S : Set G) (v : Fin ρ.dim → ℂ) :
    (∀ k ∈ closedGenerated S, Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v) ↔
      ∀ g ∈ S, Matrix.mulVec (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v := by
  constructor
  · intro h g hg
    exact h g (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hg))
  · intro h
    let H : Subgroup G :=
      { carrier := {g | Matrix.mulVec (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul]
          change Matrix.mulVec ((ρ.hom a : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * (ρ.hom b : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v
          rw [← Matrix.mulVec_mulVec, hb, ha]
        inv_mem' := by
          intro a ha
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have h1 : (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) * (ρ.hom a : Matrix _ _ ℂ) = 1 := by
            have := congrArg (fun g => (ρ.hom g : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) (inv_mul_cancel a)
            simpa using this
          calc (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ).mulVec v
              = (ρ.hom a⁻¹ : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ).mulVec
                  ((ρ.hom a : Matrix _ _ ℂ).mulVec v) := by rw [ha]
            _ = v := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] }
    have hclosed : IsClosed (H : Set G) :=
      isClosed_eq (Continuous.matrix_mulVec (continuous_subtype_val.comp ρ.continuous_hom)
        continuous_const) continuous_const
    intro k hk
    exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le H).mpr h) hclosed hk

theorem circle_not_discrete : ¬ DiscreteTopology circleAngles := by
  intro hd
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have : CompactSpace circleAngles :=
    isCompact_iff_compactSpace.mp circleAngles.isClosed'.isCompact
  have : Finite circleAngles := finite_of_compact_of_discrete
  have hinj : Function.Injective (fun x : Set.Ico (0 : ℝ) (0 + 2 * Real.pi) =>
      (⟨((x : ℝ) : AngleGroup), AddSubgroup.mem_top _⟩ : circleAngles)) := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    simp only at h
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico x.2 y.2).mp h)
  have : Finite (Set.Ico (0 : ℝ) (0 + 2 * Real.pi)) := Finite.of_injective _ hinj
  have hinf : (Set.Ico (0 : ℝ) (0 + 2 * Real.pi)).Infinite := Set.Ico_infinite (by linarith [Real.two_pi_pos])
  exact hinf (Set.toFinite _)

def cliffSet : Set AngleGroup :=
  Set.range (fun m : Fin 8 => ((((m : ℕ) : ℝ) * (Real.pi / 4) : ℝ) : AngleGroup))

theorem cliffordAngles_sub : (cliffordAngles : Set AngleGroup) ⊆ cliffSet := by
  change ((AddSubgroup.zmultiples ((Real.pi / 4 : ℝ) : AngleGroup)).topologicalClosure : Set AngleGroup) ⊆ _
  rw [AddSubgroup.topologicalClosure_coe]
  refine closure_minimal ?_ (Set.finite_range _).isClosed
  rintro _ ⟨k, rfl⟩
  refine ⟨⟨(k % 8).toNat, by omega⟩, ?_⟩
  have hk : k = 8 * (k / 8) + (((k % 8).toNat : ℕ) : ℤ) := by omega
  have hkR : (k : ℝ) = 8 * ((k / 8 : ℤ) : ℝ) + (((k % 8).toNat : ℕ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hk
    push_cast at this ⊢
    exact this
  simp only [Fin.val_mk]
  rw [← AddCircle.coe_zsmul]
  rw [show (k • (Real.pi / 4) : ℝ) = (((k % 8).toNat : ℕ) : ℝ) * (Real.pi / 4) + (k / 8 : ℤ) • (2 * Real.pi) by
    rw [zsmul_eq_mul, zsmul_eq_mul, hkR]; ring]
  rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]

theorem cliffordAngles_finite : (cliffordAngles : Set AngleGroup).Finite :=
  (Set.finite_range _).subset cliffordAngles_sub

theorem cliffordAngles_discrete : DiscreteTopology cliffordAngles := by
  have : Finite cliffordAngles := cliffordAngles_finite.to_subtype
  infer_instance

theorem pi4_mem_cliffordAngles : (((Real.pi / 4 : ℝ)) : AngleGroup) ∈ cliffordAngles :=
  AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _)

theorem rotation_periodic {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ) (k : ℤ) :
    rotation p (θ + k * (2 * Real.pi)) = rotation p θ := by
  simp only [rotation]; rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem rotation_eq_of_coe_eq {n : ℕ} (p : Fin n → Fin 4) {θ φ : ℝ}
    (h : (θ : AngleGroup) = (φ : AngleGroup)) : rotation p θ = rotation p φ := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp
    (show ((θ - φ : ℝ) : AngleGroup) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  have : θ = φ + k * (2 * Real.pi) := by rw [zsmul_eq_mul] at hk; linarith
  rw [this, rotation_periodic]

theorem lin_mul {n : ℕ} (P : Mat n) (hP : P * P = 1) (a b c d : ℂ) :
    (a • (1 : Mat n) + b • P) * (c • 1 + d • P) = (a * c + b * d) • (1 : Mat n) + (a * d + b * c) • P := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hP, smul_smul]
  module

theorem rotation_add {n : ℕ} (p : Fin n → Fin 4) (a b : ℝ) :
    rotation p a * rotation p b = rotation p (a + b) := by
  unfold rotation
  rw [lin_mul _ (pauli_sq p)]
  congr 2
  · rw [Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination ((Real.sin a : ℂ) * (Real.sin b : ℂ)) * Complex.I_sq
  · rw [Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]; ring

theorem rotation_zero {n : ℕ} (p : Fin n → Fin 4) : rotation p 0 = 1 := by
  simp [rotation]

theorem rotation_natmul {n : ℕ} (p : Fin n → Fin 4) (φ : ℝ) (m : ℕ) :
    rotation p ((m : ℝ) * φ) = rotation p φ ^ m := by
  induction m with
  | zero => simp [rotation_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← rotation_add, ih, pow_succ]

theorem rotation_conjTranspose {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ) :
    (rotation p θ)ᴴ = rotation p (-θ) := by
  unfold rotation
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (pauli_herm p).eq, Real.cos_neg, Real.sin_neg]
  congr 2
  · exact Complex.conj_ofReal _
  · rw [star_mul', Complex.ofReal_neg]
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring

theorem rotation_comm {n : ℕ} (p q : Fin n → Fin 4) (h : ¬ anti p q) (θ : ℝ) :
    pauli q * rotation p θ = rotation p θ * pauli q := by
  unfold rotation
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    one_mul, mul_one, pauli_comm p q h]

theorem anti_symm {n : ℕ} (p q : Fin n → Fin 4) (h : anti p q) : anti q p := by
  unfold anti at *
  have : (Finset.univ.filter fun i => letterAnti (q i) (p i) = true) =
      (Finset.univ.filter fun i => letterAnti (p i) (q i) = true) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize p i = a; generalize q i = b
    fin_cases a <;> fin_cases b <;> decide
  rw [this]; exact h

theorem rotation_anti {n : ℕ} (p q : Fin n → Fin 4) (h : anti p q) (θ : ℝ) :
    pauli q * rotation p θ = rotation p (-θ) * pauli q := by
  unfold rotation
  rw [mul_add, add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    one_mul, mul_one, pauli_anti q p (anti_symm p q h), Real.cos_neg, Real.sin_neg]
  push_cast
  simp only [mul_neg, neg_smul, smul_neg]

theorem exists_anti {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) : ∃ q, anti p q := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  refine ⟨fun j => if j = i then (if p i = 1 then 2 else 1) else 0, ?_⟩
  unfold anti
  have : (Finset.univ.filter fun j => letterAnti (p j)
      ((fun j => if j = i then (if p i = 1 then 2 else 1) else 0) j) = true) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj
      simp only [if_true, iff_true]
      revert hi; generalize p j = a; intro hi
      fin_cases a <;> simp_all <;> decide
    · simp only [hj, if_false, iff_false]
      generalize p j = a
      fin_cases a <;> decide
  rw [this]; simp

theorem det_rotation_sq {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    (rotation p θ).det * (rotation p θ).det = 1 := by
  obtain ⟨q, hq⟩ := exists_anti p hp
  have h1 : pauli q * rotation p θ * pauli q = rotation p (-θ) := by
    rw [rotation_anti p q hq, mul_assoc, pauli_sq, mul_one]
  have h2 : (rotation p (-θ)).det = (rotation p θ).det := by
    rw [← h1, Matrix.det_mul, Matrix.det_mul, mul_comm (pauli q).det, mul_assoc, ← Matrix.det_mul,
      pauli_sq, Matrix.det_one, mul_one]
  have h3 := congrArg Matrix.det (rotation_add p θ (-θ))
  rw [Matrix.det_mul, add_neg_cancel, rotation_zero, Matrix.det_one, h2] at h3
  exact h3

theorem det_rotation {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    (rotation p θ).det = 1 := by
  have := det_rotation_sq p hp (θ / 2)
  rw [← Matrix.det_mul, rotation_add, add_halves] at this
  exact this

theorem rotation_unitary {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ) :
    rotation p θ * star (rotation p θ) = 1 := by
  rw [Matrix.star_eq_conjTranspose, rotation_conjTranspose, rotation_add, add_neg_cancel, rotation_zero]

theorem rotation_mem_SU {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) : rotation p θ ∈ SU n :=
  Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨Matrix.mem_unitaryGroup_iff.mpr (rotation_unitary p θ), det_rotation p hp θ⟩


noncomputable def rotSU {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) : SU n := ⟨rotation p θ, rotation_mem_SU p hp θ⟩

theorem rotSU_val {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    ((rotSU p hp θ : SU n) : Mat n) = rotation p θ := rfl

theorem rotSU_inv {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) (θ : ℝ) :
    (((rotSU p hp θ)⁻¹ : SU n) : Mat n) = rotation p (-θ) := by
  rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star, rotSU_val,
    Matrix.star_eq_conjTranspose, rotation_conjTranspose]

theorem rotation_double {n : ℕ} (p : Fin n → Fin 4) (φ : ℝ) (hφ : φ = Real.pi / 4 ∨ φ = -(Real.pi / 4)) :
    ∃ j : ℕ, rotation p φ * rotation p φ = Complex.I ^ j • pauli p := by
  rw [rotation_add]
  rcases hφ with rfl | rfl
  · refine ⟨1, ?_⟩
    rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring]
    simp [rotation, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · refine ⟨3, ?_⟩
    rw [show -(Real.pi / 4) + -(Real.pi / 4) = -(Real.pi / 2) by ring]
    simp [rotation, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg, pow_succ]

theorem conj_pauli {n : ℕ} (p : Fin n → Fin 4) (φ : ℝ) (hφ : φ = Real.pi / 4 ∨ φ = -(Real.pi / 4))
    (q : Fin n → Fin 4) :
    ∃ k : ℕ, ∃ r : Fin n → Fin 4, rotation p φ * pauli q * rotation p (-φ) = Complex.I ^ k • pauli r := by
  by_cases h : anti p q
  · obtain ⟨j, hj⟩ := rotation_double p φ hφ
    obtain ⟨k, hk⟩ := pauli_mul_phase p q
    refine ⟨j + k, pmul p q, ?_⟩
    rw [mul_assoc, rotation_anti p q h, neg_neg, ← mul_assoc, hj, Matrix.smul_mul, hk, smul_smul, ← pow_add]
  · refine ⟨0, q, ?_⟩
    rw [← rotation_comm p q h, mul_assoc, rotation_add, add_neg_cancel, rotation_zero, mul_one, pow_zero, one_smul]

theorem conj_mem {n : ℕ} (p : Fin n → Fin 4) (φ : ℝ) (hφ : φ = Real.pi / 4 ∨ φ = -(Real.pi / 4))
    (V h : SU n) (hV : (V : Mat n) = rotation p φ) (hVi : ((V⁻¹ : SU n) : Mat n) = rotation p (-φ))
    (hh : h ∈ specialPauliSet n) : V * h * V⁻¹ ∈ specialPauliSet n := by
  obtain ⟨k, q, hq⟩ := hh
  obtain ⟨k', r, hr⟩ := conj_pauli p φ hφ q
  refine ⟨⟨(k + k') % 4, Nat.mod_lt _ (by norm_num)⟩, r, ?_⟩
  show (V : Mat n) * (h : Mat n) * ((V⁻¹ : SU n) : Mat n) = Complex.I ^ ((k + k') % 4) • pauli r
  rw [hV, hq, hVi, Matrix.mul_smul, Matrix.smul_mul, hr, smul_smul, ← pow_add,
    ← Complex.I_pow_eq_pow_mod]

theorem rotSU_mem_clifford {n : ℕ} (p : Fin n → Fin 4) (hp : p ≠ 0) :
    rotSU p hp (Real.pi / 4) ∈ clifford n := by
  show rotSU p hp (Real.pi / 4) ∈ Subgroup.normalizer (specialPauliSet n)
  rw [Subgroup.mem_set_normalizer_iff]
  intro h
  constructor
  · exact conj_mem p _ (Or.inl rfl) _ h (rotSU_val _ _ _) (rotSU_inv _ _ _)
  · intro hm
    have := conj_mem p (-(Real.pi / 4)) (Or.inr rfl) _ _ (rotSU_inv p hp _)
      (by rw [inv_inv, rotSU_val, neg_neg]) hm
    have e : (rotSU p hp (Real.pi / 4))⁻¹ * (rotSU p hp (Real.pi / 4) * h * (rotSU p hp (Real.pi / 4))⁻¹) *
        (rotSU p hp (Real.pi / 4))⁻¹⁻¹ = h := by group
    rwa [e] at this

theorem rotation_of_mem_cliffordAngles {n : ℕ} (p : Fin n → Fin 4) (θ : ℝ)
    (hθ : (θ : AngleGroup) ∈ cliffordAngles) : ∃ m : ℕ, rotation p θ = rotation p (Real.pi / 4) ^ m := by
  obtain ⟨m, hm⟩ := cliffordAngles_sub hθ
  refine ⟨m, ?_⟩
  rw [← rotation_natmul]
  exact (rotation_eq_of_coe_eq p hm).symm

end ConstGapCircuits.PAULib

open ConstGapCircuits

theorem solution (n : ℕ) (hn : 1 ≤ n) (p : PauliIndex n) (ρ : UnitaryRep (Cl n))
    (v : Fin ρ.dim → ℂ) :
    (∀ k ∈ thetaSubgroup (G := Cl n) (cliffordInclusion n) cliffordAngles p.val,
      (Matrix.mulVec (ρ.hom k : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v) ↔
    ∀ U : Cl n, (((U : SU n) : Mat n) = rotation p.val (Real.pi / 4) ∨
      (U : SU n) ∈ Subgroup.center (SU n)) → (Matrix.mulVec (ρ.hom U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v := by
  unfold thetaSubgroup
  rw [PAULib.closedGenerated_fixed]
  constructor
  · rintro h U (hU | hU)
    · exact h U (Or.inl ⟨Real.pi / 4, PAULib.pi4_mem_cliffordAngles, hU⟩)
    · exact h U (Or.inr ⟨PAULib.cliffordAngles_discrete, hU⟩)
  · rintro h U (⟨θ, hθ, hU⟩ | ⟨-, hU⟩)
    · obtain ⟨m, hm⟩ := PAULib.rotation_of_mem_cliffordAngles p.val θ hθ
      let V : Cl n := ⟨PAULib.rotSU p.val p.prop (Real.pi / 4), PAULib.rotSU_mem_clifford p.val p.prop⟩
      have hV : Matrix.mulVec (ρ.hom V : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v := h V (Or.inl rfl)
      have hpow : ∀ k : ℕ, (((V ^ k : Cl n) : SU n) : Mat n) = rotation p.val (Real.pi / 4) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl
      have hfix : ∀ k : ℕ, Matrix.mulVec (ρ.hom (V ^ k) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, map_mul]
          change Matrix.mulVec ((ρ.hom (V ^ k) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) *
            (ρ.hom V : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)) v = v
          rw [← Matrix.mulVec_mulVec, hV, ih]
      have hUV : U = V ^ m := Subtype.ext (Subtype.ext (by
        change ((cliffordInclusion n U : SU n) : Mat n) = _
        rw [hU, hm, hpow]))
      rw [hUV]
      exact hfix m
    · exact h U (Or.inr hU)
