-- Prove2me | solution 2 for QuantumHMMR.eigenvalue_count
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:49:49.229345+00:00
-- url     : https://prove2.me/submissions/5d6094d5-ee56-4c24-803f-2e0be934e3dc

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_72.hex_d8.Def_QAlgorithms_Papers_Independent_Extend50_P45
import Definitions.hex_2f.hex_77.Def_QuantumHMMR_IsCliffordGenSet
import Definitions.hex_37.hex_cf.Def_QuantumHMMR_momentRep
import Definitions.hex_fd.hex_e7.Def_QuantumHMMR_xiLaw
import Definitions.hex_91.hex_8a.Def_QuantumHMMR_stepLaw
import Definitions.hex_ce.hex_9c.Def_QuantumHMMR_IsGapPair
import Theorems.hex_f3.hex_ab.Thm_QuantumHMMR_eq_20
import Definitions.hex_de.hex_73.Def_QuantumHMMR_Dt
import Theorems.hex_c8.hex_24.Thm_QuantumHMMR_lemma_4_2

section
/-! Shared moment-operator algebra for `QuantumHMMR`. -/

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexOrder ComplexConjugate ENNReal

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixMeasurable
attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P45.qubitMatrixBorel

namespace QuantumHMMR.Dev.Mom

abbrev Idx (n t : ℕ) := (Fin t → Qubits n) × (Fin t → Qubits n)

variable {n t : ℕ}

instance : SecondCountableTopology (QMat n) :=
  inferInstanceAs (SecondCountableTopology (Qubits n → Qubits n → ℂ))

/-! ### The representation `U ↦ U^{⊗t} ⊗ Ū^{⊗t}` -/

lemma qtp_mul (U V : QMat n) :
    qubitTensorPower t (U * V) = qubitTensorPower t U * qubitTensorPower t V := by
  ext x y
  simp only [qubitTensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

lemma momentRep_mul (U V : QMat n) :
    momentRep t (U * V) = momentRep t U * momentRep t V := by
  ext x y
  simp only [momentRep, Matrix.of_apply, Matrix.mul_apply, qtp_mul, map_sum, map_mul]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma momentRep_conjTranspose (U : QMat n) : momentRep t Uᴴ = (momentRep t U)ᴴ := by
  ext x y
  simp only [momentRep, qubitTensorPower, Matrix.of_apply, Matrix.conjTranspose_apply,
    map_prod, star_mul', RCLike.star_def, Complex.conj_conj]

lemma momentRep_smul (c : ℂ) (hc : c * conj c = 1) (U : QMat n) :
    momentRep t (c • U) = momentRep t U := by
  ext x y
  simp only [momentRep, qubitTensorPower, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_pow]
  have h : c ^ (Finset.univ : Finset (Fin t)).card * (conj c) ^ (Finset.univ : Finset (Fin t)).card
      = 1 := by rw [← mul_pow, hc, one_pow]
  linear_combination ((∏ j, U (x.1 j) (y.1 j)) * conj (∏ j, U (x.2 j) (y.2 j))) * h

lemma continuous_momentRep_apply (x y : Idx n t) :
    Continuous fun U : QMat n => momentRep t U x y := by
  simp only [momentRep, qubitTensorPower, Matrix.of_apply]
  refine (continuous_finsetProd _ fun j _ => ?_).mul
    (Complex.continuous_conj.comp (continuous_finsetProd _ fun j _ => ?_))
  all_goals exact (continuous_apply _).comp (continuous_apply _)

lemma norm_momentRep_apply_le {U : QMat n} (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (x y : Idx n t) : ‖momentRep t U x y‖ ≤ 1 := by
  simp only [momentRep, qubitTensorPower, Matrix.of_apply, norm_mul, RCLike.norm_conj, norm_prod]
  have h : ∀ a b : Fin t → Qubits n, (∏ j, ‖U (a j) (b j)‖) ≤ 1 := fun a b =>
    Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => entry_norm_bound_of_unitary hU _ _
  exact mul_le_one₀ (h _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (h _ _)

/-! ### Laws supported on unitaries -/

/-- A probability law on matrices that is almost surely unitary. -/
def Good (μ : Measure (QMat n)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ᵐ U ∂μ, U ∈ Matrix.unitaryGroup (Qubits n) ℂ

lemma Good.integrable {μ : Measure (QMat n)} (h : Good μ) (x y : Idx n t) :
    Integrable (fun U => momentRep t U x y) μ := by
  have := h.1
  refine Integrable.of_bound (continuous_momentRep_apply x y).aestronglyMeasurable 1 ?_
  filter_upwards [h.2] with U hU
  exact norm_momentRep_apply_le hU x y

lemma moment_apply (μ : Measure (QMat n)) (x y : Idx n t) :
    balancedUnitaryMoment μ t x y = ∫ U, momentRep t U x y ∂μ := rfl

/-- If every sample fixes `B` from the left then so does the moment operator. -/
lemma moment_mul_of_ae {μ : Measure (QMat n)} (h : Good μ) (B : Matrix (Idx n t) (Idx n t) ℂ)
    (hB : ∀ᵐ U ∂μ, momentRep t U * B = B) : balancedUnitaryMoment μ t * B = B := by
  have := h.1
  ext x y
  have h1 : (balancedUnitaryMoment μ t * B) x y = ∫ U, (momentRep t U * B) x y ∂μ := by
    simp only [Matrix.mul_apply, moment_apply]
    rw [integral_finsetSum _ fun z _ => (h.integrable x z).mul_const _]
    simp only [integral_mul_const]
  rw [h1, integral_congr_ae (g := fun _ => B x y)]
  · simp
  · filter_upwards [hB] with U hU
    rw [hU]

/-- Invariance under samples and their adjoints makes the moment a Hermitian projection. -/
lemma proj_of_invariant {μ : Measure (QMat n)} (h : Good μ)
    (h1 : ∀ᵐ U ∂μ, momentRep t U * balancedUnitaryMoment μ t = balancedUnitaryMoment μ t)
    (h2 : ∀ᵐ U ∂μ, momentRep t Uᴴ * balancedUnitaryMoment μ t = balancedUnitaryMoment μ t) :
    (balancedUnitaryMoment μ t).IsHermitian ∧
      balancedUnitaryMoment μ t * balancedUnitaryMoment μ t = balancedUnitaryMoment μ t := by
  refine ⟨?_, moment_mul_of_ae h _ h1⟩
  set P := balancedUnitaryMoment μ t with hP
  have := h.1
  have key : Pᴴ * P = P := by
    ext x y
    have e : ∀ z, Pᴴ x z = ∫ U, momentRep t Uᴴ x z ∂μ := by
      intro z
      rw [Matrix.conjTranspose_apply, hP, moment_apply, RCLike.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      simp only [momentRep_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def]
    have hi : ∀ z, Integrable (fun U => momentRep t Uᴴ x z) μ := by
      intro z
      have e2 : (fun U : QMat n => momentRep t Uᴴ x z) = fun U => conj (momentRep t U z x) := by
        funext U
        simp only [momentRep_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def]
      rw [e2]
      exact Complex.conjCLE.toContinuousLinearMap.integrable_comp (h.integrable z x)
    have h3 : (Pᴴ * P) x y = ∫ U, (momentRep t Uᴴ * P) x y ∂μ := by
      simp only [Matrix.mul_apply, e]
      rw [integral_finsetSum _ fun z _ => (hi z).mul_const _]
      simp only [integral_mul_const]
    rw [h3, integral_congr_ae (g := fun _ => P x y)]
    · simp
    · filter_upwards [h2] with U hU
      rw [hU]
  have key' : Pᴴ * P = Pᴴ := by
    have := congrArg Matrix.conjTranspose key
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
  exact key'.symm.trans key

/-! ### The Haar law -/

/-- Reindexing a `2^n`-dimensional unitary into qubit coordinates. -/
def toQ (n : ℕ) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) : QMat n :=
  (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix (bitsEquivFin n) (bitsEquivFin n)

lemma continuous_toQ : Continuous (toQ n) :=
  continuous_subtype_val.matrix_submatrix _ _

lemma toQ_mem (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    toQ n U ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, toQ, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2]
  exact Matrix.submatrix_one_equiv _

lemma toQ_mul (U V : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    toQ n (U * V) = toQ n U * toQ n V := by
  rw [toQ, toQ, toQ, Matrix.submatrix_mul_equiv]
  rfl

lemma exists_toQ {W : QMat n} (hW : W ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    ∃ W' : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ, toQ n W' = W := by
  have hm : W.submatrix (bitsEquivFin n).symm (bitsEquivFin n).symm
      ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hW]
    exact Matrix.submatrix_one_equiv _
  refine ⟨⟨_, hm⟩, ?_⟩
  ext x y
  simp [toQ]

lemma haarLaw_eq : haarLaw n = Measure.map (toQ n) (Schur.unitaryHaar (2 ^ n)) := rfl

instance (d : ℕ) : IsProbabilityMeasure (Schur.unitaryHaar d) :=
  ⟨MeasureTheory.Measure.haarMeasure_self⟩

instance (d : ℕ) : (Schur.unitaryHaar d).IsMulLeftInvariant := by
  unfold Schur.unitaryHaar
  infer_instance

lemma good_haar : Good (haarLaw n) := by
  rw [haarLaw_eq]
  refine ⟨Measure.isProbabilityMeasure_map continuous_toQ.measurable.aemeasurable, ?_⟩
  have hcl : IsClosed {U : QMat n | U ∈ Matrix.unitaryGroup (Qubits n) ℂ} := by
    simp only [Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.star) continuous_const
  rw [ae_map_iff continuous_toQ.measurable.aemeasurable hcl.measurableSet]
  exact Filter.Eventually.of_forall toQ_mem

lemma haar_moment_apply (x y : Idx n t) :
    balancedUnitaryMoment (haarLaw n) t x y
      = ∫ U, momentRep t (toQ n U) x y ∂Schur.unitaryHaar (2 ^ n) := by
  rw [moment_apply, haarLaw_eq, integral_map continuous_toQ.measurable.aemeasurable
    (continuous_momentRep_apply x y).aestronglyMeasurable]

lemma momentRep_mul_haar {W : QMat n} (hW : W ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    momentRep t W * balancedUnitaryMoment (haarLaw n) t = balancedUnitaryMoment (haarLaw n) t := by
  obtain ⟨W', rfl⟩ := exists_toQ hW
  ext x y
  have hi : ∀ z, Integrable (fun U => momentRep t (toQ n U) z y) (Schur.unitaryHaar (2 ^ n)) := by
    intro z
    refine Integrable.of_bound
      ((continuous_momentRep_apply z y).comp continuous_toQ).aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun U => norm_momentRep_apply_le (toQ_mem U) _ _
  rw [Matrix.mul_apply]
  simp only [haar_moment_apply]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun z _ => (hi z).const_mul _]
  rw [← integral_mul_left_eq_self (μ := Schur.unitaryHaar (2 ^ n))
    (fun U => momentRep t (toQ n U) x y) W']
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [toQ_mul, momentRep_mul, Matrix.mul_apply]

lemma haar_proj : (balancedUnitaryMoment (haarLaw n) t).IsHermitian ∧
    balancedUnitaryMoment (haarLaw n) t * balancedUnitaryMoment (haarLaw n) t
      = balancedUnitaryMoment (haarLaw n) t := by
  refine proj_of_invariant good_haar ?_ ?_
  · filter_upwards [(good_haar (n := n)).2] with U hU
    exact momentRep_mul_haar hU
  · filter_upwards [(good_haar (n := n)).2] with U hU
    exact momentRep_mul_haar (Unitary.star_mem hU)

lemma moment_mul_haar {μ : Measure (QMat n)} (h : Good μ) :
    balancedUnitaryMoment μ t * balancedUnitaryMoment (haarLaw n) t
      = balancedUnitaryMoment (haarLaw n) t := by
  refine moment_mul_of_ae h _ ?_
  filter_upwards [h.2] with U hU
  exact momentRep_mul_haar hU

/-! ### Global phases -/

lemma phase_of_mk_eq {U V : Clifford.normalizer n}
    (h : Quotient.mk (Clifford.phaseSetoid n) U = Quotient.mk (Clifford.phaseSetoid n) V) :
    ∃ c : ℂ, c * conj c = 1 ∧ (U.val : QMat n) = c • (V.val : QMat n) := by
  have h' := Quotient.exact h
  set A : QMat n := (U.val : QMat n) with hA
  set B : QMat n := (V.val : QMat n) with hB
  have hr : ∀ ρ : QMat n, A * ρ * Aᴴ = B * ρ * Bᴴ := fun ρ => congrFun h' ρ
  have hA1 : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp U.val.2
  have hB1 : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.mp V.val.2
  have hB2 : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.val.2
  have hcomm : ∀ ρ : QMat n, (Bᴴ * A) * ρ = ρ * (Bᴴ * A) := by
    intro ρ
    have e := congrArg (fun X => Bᴴ * X * A) (hr ρ)
    simp only [Matrix.mul_assoc] at e
    rw [hA1, Matrix.mul_one, ← Matrix.mul_assoc Bᴴ B, hB1, Matrix.one_mul] at e
    rw [Matrix.mul_assoc]
    exact e
  obtain ⟨c, hc⟩ : Bᴴ * A ∈ Set.range (Matrix.scalar (Qubits n)) :=
    Matrix.mem_range_scalar_of_commute_single fun i j _ => (hcomm _).symm
  have hAc : A = c • B := by
    have e : B * (Bᴴ * A) = A := by rw [← Matrix.mul_assoc, hB2, Matrix.one_mul]
    rw [← hc] at e
    rw [← e, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨c, ?_, hAc⟩
  rw [hAc, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hB1] at hA1
  have := congrFun (congrFun hA1 (fun _ => false)) (fun _ => false)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, RCLike.star_def] at this
  rw [mul_comm]; exact this

lemma momentRep_eq_of_mk_eq {U V : Clifford.normalizer n}
    (h : Quotient.mk (Clifford.phaseSetoid n) U = Quotient.mk (Clifford.phaseSetoid n) V) :
    momentRep t (U.val : QMat n) = momentRep t (V.val : QMat n) := by
  obtain ⟨c, hc, e⟩ := phase_of_mk_eq h
  rw [e, momentRep_smul c hc]

lemma mk_representative (q : Clifford.ProjectiveGroup n) :
    Quotient.mk (Clifford.phaseSetoid n) (Clifford.representative q) = q := Quotient.out_eq q

/-! ### The global Clifford law -/

section Cliff

variable [Fintype (Clifford.ProjectiveGroup n)]

lemma cliffordLaw_eq : cliffordLaw n = ∑ C : Clifford.ProjectiveGroup n,
    ((Fintype.card (Clifford.ProjectiveGroup n) : ℝ≥0∞))⁻¹ •
      Measure.dirac ((Clifford.representative C).val.val) := by
  unfold cliffordLaw
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Clifford.uniformGlobalEnsemble, PMF.uniformOfFintype_apply]

lemma card_ne_zero' : (Fintype.card (Clifford.ProjectiveGroup n) : ℝ≥0∞) ≠ 0 := by
  have : Nonempty (Clifford.ProjectiveGroup n) := Clifford.projectiveNonempty n
  exact_mod_cast Fintype.card_ne_zero

lemma good_clifford : Good (cliffordLaw n) := by
  rw [cliffordLaw_eq]
  constructor
  · constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel card_ne_zero' (ENNReal.natCast_ne_top _)
  · rw [ae_iff, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    simp [(Clifford.representative C).val.2]

lemma clifford_moment :
    balancedUnitaryMoment (cliffordLaw n) t
      = ((Fintype.card (Clifford.ProjectiveGroup n) : ℂ))⁻¹ •
        ∑ C : Clifford.ProjectiveGroup n, momentRep t ((Clifford.representative C).val.val) := by
  ext x y
  have hfin : ((Fintype.card (Clifford.ProjectiveGroup n) : ℝ≥0∞))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr card_ne_zero'
  rw [moment_apply, cliffordLaw_eq, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, Matrix.smul_apply, Matrix.sum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  · intro C _
    exact (integrable_dirac (by simp)).smul_measure hfin

lemma momentRep_mul_clifford (W : Clifford.normalizer n) :
    momentRep t (W.val : QMat n) * balancedUnitaryMoment (cliffordLaw n) t
      = balancedUnitaryMoment (cliffordLaw n) t := by
  rw [clifford_moment, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  let σ : Clifford.ProjectiveGroup n → Clifford.ProjectiveGroup n :=
    fun q => Quotient.mk (Clifford.phaseSetoid n) (W * Clifford.representative q)
  have hinj : Function.Injective σ := by
    intro a b hab
    have h' := Quotient.exact hab
    have : Quotient.mk (Clifford.phaseSetoid n) (Clifford.representative a)
        = Quotient.mk (Clifford.phaseSetoid n) (Clifford.representative b) := by
      apply Quotient.sound
      show conjSuperop _ = conjSuperop _
      funext ρ
      have e := congrFun h' ρ
      simp only [conjSuperop, Subgroup.coe_mul, Submonoid.coe_mul,
        Matrix.conjTranspose_mul] at e ⊢
      have hW : (W.val : QMat n)ᴴ * (W.val : QMat n) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp W.val.2
      have e2 := congrArg (fun X => (W.val : QMat n)ᴴ * X * (W.val : QMat n)) e
      simp only [Matrix.mul_assoc] at e2
      simp only [hW, Matrix.mul_one] at e2
      simp only [← Matrix.mul_assoc, hW, Matrix.one_mul] at e2
      exact e2
    rwa [mk_representative, mk_representative] at this
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hinj
  refine Fintype.sum_bijective σ hbij _ _ fun q => ?_
  have e : momentRep t ((Clifford.representative (σ q)).val.val)
      = momentRep t ((W * Clifford.representative q).val.val) :=
    momentRep_eq_of_mk_eq (mk_representative _)
  rw [e, Subgroup.coe_mul, Submonoid.coe_mul, momentRep_mul]

lemma clifford_proj : (balancedUnitaryMoment (cliffordLaw n) t).IsHermitian ∧
    balancedUnitaryMoment (cliffordLaw n) t * balancedUnitaryMoment (cliffordLaw n) t
      = balancedUnitaryMoment (cliffordLaw n) t := by
  have hae : ∀ᵐ U ∂cliffordLaw n, ∃ W : Clifford.normalizer n, (W.val : QMat n) = U := by
    rw [cliffordLaw_eq, ae_iff, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun C _ => ?_
    rw [Measure.smul_apply, Measure.dirac_apply]
    simp
  refine proj_of_invariant good_clifford ?_ ?_
  · filter_upwards [hae] with U hU
    obtain ⟨W, rfl⟩ := hU
    exact momentRep_mul_clifford W
  · filter_upwards [hae] with U hU
    obtain ⟨W, rfl⟩ := hU
    exact momentRep_mul_clifford W⁻¹

end Cliff

/-! ### The insertion law -/

def rot (n : ℕ) (φ : ℝ) : QMat n := firstWireLift n (rotZ φ)

lemma rot_eq (hn : 0 < n) (φ : ℝ) : rot n φ = Matrix.diagonal fun x =>
    Complex.exp ((if x ⟨0, hn⟩ then (-1 : ℂ) else 1) * φ * Complex.I) := by
  ext x y
  simp only [rot, firstWireLift, dif_pos hn, rotZ]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    split <;> congr 1 <;> ring
  · rw [Matrix.diagonal_apply_ne _ hxy]
    split
    · rename_i h
      refine Matrix.diagonal_apply_ne _ fun h0 => hxy ?_
      funext q
      by_cases hq : q.val = 0
      · have : q = ⟨0, hn⟩ := Fin.ext hq
        rw [this]; exact congrFun h0 0
      · exact h q hq
    · rfl

lemma rot_add (hn : 0 < n) (φ ψ : ℝ) : rot n (φ + ψ) = rot n φ * rot n ψ := by
  rw [rot_eq hn, rot_eq hn, rot_eq hn, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rot_zero (hn : 0 < n) : rot n 0 = 1 := by
  rw [rot_eq hn]
  simp

lemma rot_periodic (hn : 0 < n) : Function.Periodic (rot n) (2 * Real.pi) := by
  intro φ
  rw [rot_add hn]
  have : rot n (2 * Real.pi) = 1 := by
    rw [rot_eq hn, ← Matrix.diagonal_one]
    congr 1
    funext x
    split
    · have : (-1 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    · have : (1 : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I]
  rw [this, Matrix.mul_one]

lemma rot_conjTranspose (hn : 0 < n) (φ : ℝ) : (rot n φ)ᴴ = rot n (-φ) := by
  rw [rot_eq hn, rot_eq hn, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  rw [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  split <;> simp

lemma rot_mem (hn : 0 < n) (φ : ℝ) : rot n φ ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, rot_conjTranspose hn,
    ← rot_add hn, add_neg_cancel, rot_zero hn]

lemma continuous_rot (hn : 0 < n) : Continuous (rot n) := by
  have : rot n = fun φ : ℝ => Matrix.diagonal fun x : Qubits n =>
      Complex.exp ((if x ⟨0, hn⟩ then (-1 : ℂ) else 1) * φ * Complex.I) := funext (rot_eq hn)
  rw [this]
  refine Continuous.matrix_diagonal (continuous_pi fun x => ?_)
  fun_prop

lemma xiLaw_eq : xiLaw n = Measure.map (rot n)
    (ProbabilityTheory.cond volume (Set.Ico 0 (2 * Real.pi))) := rfl

lemma xi_prob : IsProbabilityMeasure
    (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ico 0 (2 * Real.pi))) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Ico, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  · rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

lemma good_xi (hn : 0 < n) : Good (xiLaw n) := by
  have := xi_prob
  rw [xiLaw_eq]
  refine ⟨Measure.isProbabilityMeasure_map (continuous_rot hn).measurable.aemeasurable, ?_⟩
  have hcl : IsClosed {U : QMat n | U ∈ Matrix.unitaryGroup (Qubits n) ℂ} := by
    simp only [Matrix.mem_unitaryGroup_iff]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.star) continuous_const
  rw [ae_map_iff (continuous_rot hn).measurable.aemeasurable hcl.measurableSet]
  exact Filter.Eventually.of_forall (rot_mem hn)

lemma xi_moment_apply (hn : 0 < n) (x y : Idx n t) :
    balancedUnitaryMoment (xiLaw n) t x y
      = ((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0:ℝ)..(2 * Real.pi), momentRep t (rot n φ) x y := by
  rw [moment_apply, xiLaw_eq, integral_map (continuous_rot hn).measurable.aemeasurable
    (continuous_momentRep_apply x y).aestronglyMeasurable, ProbabilityTheory.cond,
    integral_smul_measure, Real.volume_Ico, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_Ico_eq_integral_Ioc]

lemma momentRep_rot_mul_xi (hn : 0 < n) (ψ : ℝ) :
    momentRep t (rot n ψ) * balancedUnitaryMoment (xiLaw n) t
      = balancedUnitaryMoment (xiLaw n) t := by
  ext x y
  have hc : ∀ a b : Idx n t, Continuous fun φ => momentRep t (rot n φ) a b := fun a b =>
    (continuous_momentRep_apply a b).comp (continuous_rot hn)
  have hper : Function.Periodic (fun φ => momentRep t (rot n φ) x y) (2 * Real.pi) := by
    intro φ
    simp only [rot_periodic hn φ]
  rw [Matrix.mul_apply]
  simp only [xi_moment_apply hn, mul_smul_comm]
  rw [← Finset.smul_sum]
  congr 1
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum
    (fun z _ => (continuous_const.fun_mul (hc z y)).intervalIntegrable _ _)]
  have e : (fun φ => ∑ z, momentRep t (rot n ψ) x z * momentRep t (rot n φ) z y)
      = fun φ => momentRep t (rot n (ψ + φ)) x y := by
    funext φ
    rw [rot_add hn, momentRep_mul, Matrix.mul_apply]
  rw [e, intervalIntegral.integral_comp_add_left (fun φ => momentRep t (rot n φ) x y), add_zero]
  have := hper.intervalIntegral_add_eq ψ 0
  rwa [zero_add] at this

lemma xi_proj (hn : 0 < n) : (balancedUnitaryMoment (xiLaw n) t).IsHermitian ∧
    balancedUnitaryMoment (xiLaw n) t * balancedUnitaryMoment (xiLaw n) t
      = balancedUnitaryMoment (xiLaw n) t := by
  have hcl : IsClosed (Set.range (rot n)) := by
    have e : Set.range (rot n) = rot n '' Set.Icc 0 (0 + 2 * Real.pi) :=
      ((rot_periodic hn).image_Icc Real.two_pi_pos 0).symm
    rw [e]
    exact (isCompact_Icc.image (continuous_rot hn)).isClosed
  have hae : ∀ᵐ U ∂xiLaw n, U ∈ Set.range (rot n) := by
    rw [xiLaw_eq]
    exact (ae_map_iff (continuous_rot hn).measurable.aemeasurable hcl.measurableSet).mpr
      (Filter.Eventually.of_forall fun φ => ⟨φ, rfl⟩)
  refine proj_of_invariant (good_xi hn) ?_ ?_
  · filter_upwards [hae] with U hU
    obtain ⟨φ, rfl⟩ := hU
    exact momentRep_rot_mul_xi hn φ
  · filter_upwards [hae] with U hU
    obtain ⟨φ, rfl⟩ := hU
    rw [rot_conjTranspose hn]
    exact momentRep_rot_mul_xi hn _

/-! ### The local Clifford law -/

lemma edgeLift_conjTranspose (i : Fin n) (U : QMat 2) :
    (edgeLift i U)ᴴ = edgeLift i Uᴴ := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  simp only [edgeLift]
  have h : (∀ q, q ≠ i → q ≠ nextWire i → y q = x q)
      ↔ (∀ q, q ≠ i → q ≠ nextWire i → x q = y q) :=
    ⟨fun h q h1 h2 => (h q h1 h2).symm, fun h q h1 h2 => (h q h1 h2).symm⟩
  by_cases hc : ∀ q, q ≠ i → q ≠ nextWire i → x q = y q
  · rw [if_pos (h.mpr hc), if_pos hc, Matrix.conjTranspose_apply]
  · rw [if_neg (mt h.mp hc), if_neg hc, star_zero]

lemma edgeLift_smul (i : Fin n) (c : ℂ) (U : QMat 2) :
    edgeLift i (c • U) = c • edgeLift i U := by
  ext x y
  simp only [edgeLift, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

/-- The matrix of the update `g` on edge `i`. -/
def eg (i : Fin n) (g : Clifford.ProjectiveGroup 2) : QMat n :=
  edgeLift i (Clifford.representative g).val.val

lemma eg_mem (hn : 2 ≤ n) (i : Fin n) (g : Clifford.ProjectiveGroup 2) :
    ∃ V : Clifford.normalizer n, (V.val : QMat n) = eg i g := by
  obtain ⟨V, hV, e⟩ := (QuantumHMMR.eq_20 n).2.2.2.1 hn i (Clifford.representative g)
  exact ⟨⟨V, hV⟩, e⟩

lemma chiLaw_eq (G : Finset (Clifford.ProjectiveGroup 2)) : chiLaw G n
    = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, ((G.card : ℝ≥0∞)⁻¹ • ∑ g ∈ G, Measure.dirac (eg i g)) := rfl

lemma good_chi (hn : 2 ≤ n) {G : Finset (Clifford.ProjectiveGroup 2)} (hG : G.Nonempty) :
    Good (chiLaw (n := n) G) := by
  rw [chiLaw_eq]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hG0 : (G.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  constructor
  · constructor
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul, measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.inv_mul_cancel hG0 (ENNReal.natCast_ne_top _), mul_one,
      ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top _)]
  · rw [ae_iff, Measure.smul_apply, Measure.finsetSum_apply]
    rw [Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
    intro g _
    obtain ⟨V, hV⟩ := eg_mem hn i g
    rw [Measure.dirac_apply]
    simp [← hV, V.val.2]

lemma chi_moment (G : Finset (Clifford.ProjectiveGroup 2)) (hG : G.Nonempty) (hn : 0 < n) :
    balancedUnitaryMoment (chiLaw (n := n) G) t
      = (n : ℂ)⁻¹ • ∑ i : Fin n, (G.card : ℂ)⁻¹ • ∑ g ∈ G, momentRep t (eg i g) := by
  ext x y
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hG0 : (G.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  have h1 : ∀ i : Fin n, ∀ g, Integrable (fun U => momentRep t U x y) (Measure.dirac (eg i g)) :=
    fun i g => integrable_dirac (by simp)
  have h2 : ∀ i : Fin n, Integrable (fun U => momentRep t U x y)
      ((G.card : ℝ≥0∞)⁻¹ • ∑ g ∈ G, Measure.dirac (eg i g)) := fun i =>
    (integrable_finsetSum_measure.mpr fun g _ => h1 i g).smul_measure (ENNReal.inv_ne_top.mpr hG0)
  rw [moment_apply, chiLaw_eq, integral_smul_measure, integral_finsetSum_measure fun i _ => h2 i]
  simp only [integral_smul_measure, integral_finsetSum_measure fun g _ => h1 _ g, integral_dirac,
    Matrix.smul_apply, Matrix.sum_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]

lemma chi_herm (hn : 0 < n) {G : Finset (Clifford.ProjectiveGroup 2)} (hG : IsCliffordGenSet G) :
    (balancedUnitaryMoment (chiLaw (n := n) G) t).IsHermitian := by
  have hne : G.Nonempty := ⟨_, hG.1⟩
  unfold Matrix.IsHermitian
  rw [chi_moment G hne hn]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  set σ : Clifford.ProjectiveGroup 2 → Clifford.ProjectiveGroup 2 :=
    fun g => Quotient.mk (Clifford.phaseSetoid 2) (Clifford.representative g)⁻¹ with hσ
  have hσm : ∀ g ∈ G, σ g ∈ G := hG.2.1
  have hrep : ∀ g, ∃ c : ℂ, c * conj c = 1 ∧ ((Clifford.representative (σ g)).val.val : QMat 2)
      = c • ((Clifford.representative g).val.val : QMat 2)ᴴ := by
    intro g
    obtain ⟨c, hc, e⟩ := phase_of_mk_eq (mk_representative (σ g))
    exact ⟨c, hc, e⟩
  have hinv : ∀ g, σ (σ g) = g := by
    intro g
    obtain ⟨c, hc, e⟩ := hrep g
    conv_rhs => rw [← mk_representative g]
    apply Quotient.sound
    show conjSuperop _ = conjSuperop _
    have e' : (((Clifford.representative (σ g))⁻¹).val.val : QMat 2)
        = conj c • ((Clifford.representative g).val.val : QMat 2) := by
      show ((Clifford.representative (σ g)).val.val : QMat 2)ᴴ = _
      rw [e, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, RCLike.star_def]
    funext ρ
    simp only [conjSuperop, e', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, RCLike.star_def, Complex.conj_conj]
    rw [hc, one_smul]
  have hR : ∀ g, momentRep t (eg i (σ g)) = (momentRep t (eg i g))ᴴ := by
    intro g
    obtain ⟨c, hc, e⟩ := hrep g
    rw [eg, e, edgeLift_smul, momentRep_smul c hc, ← edgeLift_conjTranspose,
      momentRep_conjTranspose, eg]
  refine Finset.sum_nbij' σ σ hσm hσm (fun g _ => hinv g) (fun g _ => hinv g) fun g _ => ?_
  rw [hR]

section Chi

variable [Fintype (Clifford.ProjectiveGroup n)]

lemma chi_mul_clifford (hn : 2 ≤ n) {G : Finset (Clifford.ProjectiveGroup 2)}
    (hG : G.Nonempty) :
    balancedUnitaryMoment (chiLaw (n := n) G) t * balancedUnitaryMoment (cliffordLaw n) t
      = balancedUnitaryMoment (cliffordLaw n) t := by
  refine moment_mul_of_ae (good_chi hn hG) _ ?_
  have hae : ∀ᵐ U ∂chiLaw (n := n) G, ∃ W : Clifford.normalizer n, (W.val : QMat n) = U := by
    rw [chiLaw_eq, ae_iff, Measure.smul_apply, Measure.finsetSum_apply]
    rw [Finset.sum_eq_zero, smul_zero]
    intro i _
    rw [Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
    intro g _
    obtain ⟨V, hV⟩ := eg_mem hn i g
    have h : eg i g ∉ {a : QMat n | ¬∃ W : Clifford.normalizer n, (W.val : QMat n) = a} :=
      fun h => h ⟨V, hV⟩
    have hfin : {a : QMat n | ¬∃ W : Clifford.normalizer n, (W.val : QMat n) = a}
        = (Set.range fun W : Clifford.normalizer n => (W.val : QMat n))ᶜ := rfl
    rw [Measure.dirac_apply, Set.indicator_of_notMem h]
  filter_upwards [hae] with U hU
  obtain ⟨W, rfl⟩ := hU
  exact momentRep_mul_clifford W

end Chi

/-! ### Mixtures and the one-step law -/

lemma moment_mix {μ ν : Measure (QMat n)} (hμ : Good μ) (hν : Good ν) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    Good (ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν) ∧
    balancedUnitaryMoment (ENNReal.ofReal (1 - p) • μ + ENNReal.ofReal p • ν) t
      = ((1 - p : ℝ) : ℂ) • balancedUnitaryMoment μ t
        + (p : ℂ) • balancedUnitaryMoment ν t := by
  have := hμ.1
  have := hν.1
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0, sub_add_cancel, ENNReal.ofReal_one]
  · rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure hμ.2 _, Measure.ae_smul_measure hν.2 _⟩
  · ext x y
    rw [moment_apply, integral_add_measure
      ((hμ.integrable x y).smul_measure ENNReal.ofReal_ne_top)
      ((hν.integrable x y).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hp0]
    simp only [Matrix.add_apply, Matrix.smul_apply, moment_apply, Complex.real_smul, smul_eq_mul]

lemma step_moment (hn : 2 ≤ n) {G : Finset (Clifford.ProjectiveGroup 2)} (hG : G.Nonempty)
    (m : ℕ) (hm : 1 ≤ m) :
    Good (stepLaw G n m) ∧
    balancedUnitaryMoment (stepLaw G n m) t
      = ((1 - (m : ℝ)⁻¹ : ℝ) : ℂ) • balancedUnitaryMoment (chiLaw (n := n) G) t
        + (((m : ℝ)⁻¹ : ℝ) : ℂ) • balancedUnitaryMoment (xiLaw n) t :=
  moment_mix (good_chi hn hG) (good_xi (by omega)) _ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm))

/-! ### Quadratic forms -/

section QF

variable {ι : Type*} [Fintype ι]

def nsq (v : ι → ℂ) : ℝ := (star v ⬝ᵥ v).re
def qf (A : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ := (star v ⬝ᵥ (A *ᵥ v)).re

lemma nsq_eq_norm (v : ι → ℂ) : nsq v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, nsq, dotProduct_comm]
  rfl

lemma nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := by rw [nsq_eq_norm]; positivity

lemma herm_dot {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u v : ι → ℂ) :
    star u ⬝ᵥ (A *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, hA.eq, Matrix.dotProduct_mulVec]

lemma qf_proj {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (v : ι → ℂ) :
    qf P v = nsq (P *ᵥ v) := by
  unfold qf nsq
  conv_lhs => rw [← hP2, ← Matrix.mulVec_mulVec, herm_dot hP]

lemma nsq_add (a b : ι → ℂ) : nsq (a + b) = nsq a + nsq b + 2 * (star a ⬝ᵥ b).re := by
  have h : (star b ⬝ᵥ a).re = (star a ⬝ᵥ b).re := by
    rw [Matrix.star_dotProduct, dotProduct_comm, RCLike.star_def, Complex.conj_re, dotProduct_comm]
  simp only [nsq, star_add, add_dotProduct, dotProduct_add, Complex.add_re, h]
  ring

lemma nsq_proj_le [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P.IsHermitian) (hP2 : P * P = P) (v : ι → ℂ) :
    nsq (P *ᵥ v) ≤ nsq v := by
  have h0 : (star (P *ᵥ v) ⬝ᵥ (v - P *ᵥ v)).re = 0 := by
    rw [← herm_dot hP, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP2, sub_self, dotProduct_zero,
      Complex.zero_re]
  have h := nsq_add (P *ᵥ v) (v - P *ᵥ v)
  rw [add_sub_cancel, h0] at h
  have := nsq_nonneg (v - P *ᵥ v)
  linarith

section Norm

variable [DecidableEq ι]

open scoped Matrix.Norms.L2Operator

lemma abs_qf_le (E : Matrix ι ι ℂ) (v : ι → ℂ) : |qf E v| ≤ specNorm E * nsq v := by
  have h1 : qf E v = RCLike.re (inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 (E *ᵥ v))) := by
    rw [EuclideanSpace.inner_toLp_toLp, qf, dotProduct_comm]
    rfl
  have h2 : ‖WithLp.toLp 2 (E *ᵥ v)‖ ≤ specNorm E * ‖WithLp.toLp 2 v‖ :=
    Matrix.l2_opNorm_mulVec E (WithLp.toLp 2 v)
  rw [h1, nsq_eq_norm]
  calc _ ≤ ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 (E *ᵥ v)‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖WithLp.toLp 2 v‖ * (specNorm E * ‖WithLp.toLp 2 v‖) := by gcongr
    _ = specNorm E * ‖WithLp.toLp 2 v‖ ^ 2 := by ring

end Norm

end QF

/-! ### The packaged facts used by Eqs. (16), (17) and the eigenvalue count -/

/-- The facts about the moment operators used by Eqs. (16), (17) and the eigenvalue count. -/
structure Setup {ι : Type*} [Fintype ι] [DecidableEq ι] (Mχ MC MH Mξ : Matrix ι ι ℂ)
    (γ a n : ℝ) : Prop where
  hχ : Mχ.IsHermitian
  hC : MC.IsHermitian
  hC2 : MC * MC = MC
  hH : MH.IsHermitian
  hH2 : MH * MH = MH
  hX : Mξ.IsHermitian
  hX2 : Mξ * Mξ = Mξ
  χH : Mχ * MH = MH
  ξH : Mξ * MH = MH
  CH : MC * MH = MH
  χC : Mχ * MC = MC
  gap : specNorm (Mχ - MC) ≤ 1 - γ / n
  psd : (MC * (1 - Mξ) * MC - (a : ℂ) • (MC - MH)).PosSemidef

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Mχ MC MH Mξ : Matrix ι ι ℂ} {γ a n : ℝ}

lemma qf_sub (A B : Matrix ι ι ℂ) (v : ι → ℂ) : qf (A - B) v = qf A v - qf B v := by
  simp only [qf, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma qf_add (A B : Matrix ι ι ℂ) (v : ι → ℂ) : qf (A + B) v = qf A v + qf B v := by
  simp only [qf, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma qf_smul (r : ℝ) (A : Matrix ι ι ℂ) (v : ι → ℂ) : qf ((r : ℂ) • A) v = r * qf A v := by
  simp only [qf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma Setup.abs_E (S : Setup Mχ MC MH Mξ γ a n) (v : ι → ℂ) :
    |qf (Mχ - MC) v| ≤ (1 - γ / n) * nsq v :=
  (abs_qf_le _ v).trans (mul_le_mul_of_nonneg_right S.gap (nsq_nonneg v))

end

lemma arith {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) {n A : ℕ} (hA : 1 ≤ A) (hn : 2 ≤ n)
    (hbig : (4 + a) / γ ≤ n) :
    let p : ℝ := ((A * n ^ 2 : ℕ) : ℝ)⁻¹
    0 < p ∧ p ≤ 1 / 4 ∧ a * p / 2 ≤ (1 - p) * γ / n - 2 * p ∧ 1 ≤ A * n ^ 2 := by
  intro p
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnat : 1 ≤ A * n ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm : (n : ℝ) ^ 2 ≤ ((A * n ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (n ^ 2) hA
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hp0 : 0 < p := inv_pos.mpr (by linarith)
  have hpm : p * (n : ℝ) ^ 2 ≤ 1 := by
    have : p * ((A * n ^ 2 : ℕ) : ℝ) = 1 :=
      inv_mul_cancel₀ (by linarith : (0 : ℝ) < ((A * n ^ 2 : ℕ) : ℝ)).ne'
    exact (mul_le_mul_of_nonneg_left hm hp0.le).trans_eq this
  have hp4 : p ≤ 1 / 4 := by nlinarith
  refine ⟨hp0, hp4, ?_, hnat⟩
  have hg : 4 + a ≤ n * γ := (div_le_iff₀ hγ).mp hbig
  have h1 : p * (4 + a) * n ≤ γ := by
    have : p * (4 + a) * n ≤ p * (n * γ) * n := by
      have := mul_le_mul_of_nonneg_left hg hp0.le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have e : p * (n * γ) * n = (p * (n : ℝ) ^ 2) * γ := by ring
    have := mul_le_mul_of_nonneg_right hpm hγ.le
    linarith
  have h2 : a * p / 2 + 2 * p ≤ γ / 2 / n := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h3 : γ / 2 / n ≤ (1 - p) * γ / n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  linarith

lemma setup {n t : ℕ} [Fintype (Clifford.ProjectiveGroup n)]
    {G : Finset (Clifford.ProjectiveGroup 2)} (hG : IsCliffordGenSet G) (hn : 2 ≤ n) {γ a : ℝ}
    (hgap : specNorm (balancedUnitaryMoment (chiLaw G n) t
      - balancedUnitaryMoment (cliffordLaw n) t) ≤ 1 - γ / n)
    (hpsd : (balancedUnitaryMoment (cliffordLaw n) t * (1 - balancedUnitaryMoment (xiLaw n) t) *
        balancedUnitaryMoment (cliffordLaw n) t -
      a • (balancedUnitaryMoment (cliffordLaw n) t
        - balancedUnitaryMoment (haarLaw n) t)).PosSemidef) :
    Setup (balancedUnitaryMoment (chiLaw (n := n) G) t) (balancedUnitaryMoment (cliffordLaw n) t)
      (balancedUnitaryMoment (haarLaw n) t) (balancedUnitaryMoment (xiLaw n) t) γ a n := by
  have hne : G.Nonempty := ⟨_, hG.1⟩
  have h0 : 0 < n := by omega
  exact
    { hχ := chi_herm h0 hG
      hC := clifford_proj.1
      hC2 := clifford_proj.2
      hH := haar_proj.1
      hH2 := haar_proj.2
      hX := (xi_proj h0).1
      hX2 := (xi_proj h0).2
      χH := moment_mul_haar (good_chi hn hne)
      ξH := moment_mul_haar (good_xi h0)
      CH := moment_mul_haar good_clifford
      χC := chi_mul_clifford hn hne
      gap := hgap
      psd := by rwa [Complex.coe_smul] }

end QuantumHMMR.Dev.Mom
end
end

section
/-! Eigenvalue counting for Hermitian matrices, and quadratic-form bounds for the walk. -/

noncomputable section

open scoped Matrix ComplexOrder
open QuantumHMMR.Dev.Mom

namespace QuantumHMMR.Dev.Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

def ev (hA : A.IsHermitian) (i : ι) : ι → ℂ := ⇑(hA.eigenvectorBasis i)

lemma mulVec_ev (hA : A.IsHermitian) (i : ι) :
    A *ᵥ ev hA i = (hA.eigenvalues i : ℂ) • ev hA i := by
  rw [ev, hA.mulVec_eigenvectorBasis]
  funext x
  simp [Complex.real_smul]

lemma pow_mulVec_ev (hA : A.IsHermitian) (k : ℕ) (i : ι) :
    (A ^ k) *ᵥ ev hA i = ((hA.eigenvalues i : ℂ) ^ k) • ev hA i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, mulVec_ev, Matrix.mulVec_smul, ih, smul_smul,
      pow_succ, mul_comm]

lemma ev_orth (hA : A.IsHermitian) (i j : ι) :
    star (ev hA i) ⬝ᵥ ev hA j = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

lemma dot_expand (hA : A.IsHermitian) (s : Finset ι) (c d : ι → ℂ) :
    star (∑ i ∈ s, c i • ev hA i) ⬝ᵥ (∑ i ∈ s, d i • ev hA i)
      = ∑ i ∈ s, star (c i) * d i := by
  rw [star_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [dotProduct_sum, Finset.sum_eq_single i]
  · simp only [star_smul, smul_dotProduct, dotProduct_smul, ev_orth, if_true, smul_eq_mul,
      mul_one]
    ring
  · intro j _ hj
    simp only [star_smul, smul_dotProduct, dotProduct_smul, ev_orth, if_neg (Ne.symm hj),
      smul_eq_mul, mul_zero]
  · intro h; exact absurd hi h

lemma nsq_expand (hA : A.IsHermitian) (s : Finset ι) (c : ι → ℂ) :
    nsq (∑ i ∈ s, c i • ev hA i) = ∑ i ∈ s, Complex.normSq (c i) := by
  rw [nsq, dot_expand, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

lemma pow_expand (hA : A.IsHermitian) (s : Finset ι) (c : ι → ℂ) (k : ℕ) :
    (A ^ k) *ᵥ (∑ i ∈ s, c i • ev hA i)
      = ∑ i ∈ s, (c i * (hA.eigenvalues i : ℂ) ^ k) • ev hA i := by
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, pow_mulVec_ev, smul_smul]

lemma qf_expand (hA : A.IsHermitian) (s : Finset ι) (c : ι → ℂ) :
    qf A (∑ i ∈ s, c i • ev hA i) = ∑ i ∈ s, hA.eigenvalues i * Complex.normSq (c i) := by
  have h := pow_expand hA s c 1
  simp only [pow_one] at h
  rw [qf, h, dot_expand, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]

lemma qf_ev (hA : A.IsHermitian) (i : ι) : qf A (ev hA i) = hA.eigenvalues i := by
  rw [qf, mulVec_ev, dotProduct_smul, ev_orth, if_pos rfl, smul_eq_mul, mul_one,
    Complex.ofReal_re]

lemma nsq_ev (hA : A.IsHermitian) (i : ι) : nsq (ev hA i) = 1 := by
  rw [nsq, ev_orth, if_pos rfl, Complex.one_re]

/-- The span of the eigenvectors indexed by `s`. -/
def espan (hA : A.IsHermitian) (s : Finset ι) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ (Set.range fun i : s => ev hA i)

lemma finrank_espan (hA : A.IsHermitian) (s : Finset ι) :
    Module.finrank ℂ (espan hA s) = s.card := by
  have hli : LinearIndependent ℂ fun i : s => ev hA i := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun v => star (ev hA i) ⬝ᵥ v) hg
    simp only [dotProduct_sum, dotProduct_smul, ev_orth, dotProduct_zero, smul_eq_mul] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj
      rw [if_neg (fun e => hj (Subtype.ext e.symm)), mul_zero]
    · simp
  rw [espan, finrank_span_eq_card hli, Fintype.card_coe]

lemma mem_espan (hA : A.IsHermitian) (s : Finset ι) {v : ι → ℂ} (hv : v ∈ espan hA s) :
    ∃ c : ι → ℂ, v = ∑ i ∈ s, c i • ev hA i := by
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  refine ⟨fun i => if h : i ∈ s then g ⟨i, h⟩ else 0, ?_⟩
  rw [← hg, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun i _ => by simp

lemma eq_zero_of_coeff (hA : A.IsHermitian) (s : Finset ι) (c : ι → ℂ)
    (h : ∀ i ∈ s, Complex.normSq (c i) ≤ 0) : (∑ i ∈ s, c i • ev hA i) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have : c i = 0 :=
    Complex.normSq_eq_zero.mp (le_antisymm (h i hi) (Complex.normSq_nonneg _))
  rw [this, zero_smul]

/-- Min-max: if the Rayleigh quotient is at most `θ` on `ker C`, then at most `rank C`
eigenvalues exceed `θ`. -/
lemma card_gt_le_rank (hA : A.IsHermitian) (C : Matrix ι ι ℂ) (θ : ℝ)
    (h : ∀ v, C *ᵥ v = 0 → qf A v ≤ θ * nsq v) :
    (Finset.univ.filter fun i => θ < hA.eigenvalues i).card ≤ C.rank := by
  set s := Finset.univ.filter fun i => θ < hA.eigenvalues i with hs
  rw [← finrank_espan hA s, Matrix.rank]
  let f : espan hA s →ₗ[ℂ] LinearMap.range C.mulVecLin :=
    (C.mulVecLin.comp (espan hA s).subtype).codRestrict _ fun v => ⟨v.1, rfl⟩
  refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hCv : C *ᵥ (v : ι → ℂ) = 0 := congrArg Subtype.val hv
  obtain ⟨c, hc⟩ := mem_espan hA s v.2
  have h1 := h _ hCv
  rw [hc, qf_expand, nsq_expand, Finset.mul_sum, ← sub_nonpos, ← Finset.sum_sub_distrib] at h1
  have hpos : ∀ i ∈ s, 0 ≤ hA.eigenvalues i * Complex.normSq (c i) - θ * Complex.normSq (c i) := by
    intro i hi
    have : θ < hA.eigenvalues i := (Finset.mem_filter.mp hi).2
    have := mul_le_mul_of_nonneg_right this.le (Complex.normSq_nonneg (c i))
    linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp (le_antisymm h1 (Finset.sum_nonneg hpos))
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero, hc]
  refine eq_zero_of_coeff hA s c fun i hi => ?_
  have hlt : θ < hA.eigenvalues i := (Finset.mem_filter.mp hi).2
  have := h0 i hi
  rw [← sub_mul] at this
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · exact h2.le

/-! ### Bounds for the walk -/

section Walk

variable {Mχ MC MH Mξ : Matrix ι ι ℂ} {γ a n p : ℝ}

lemma walk_herm (S : Setup Mχ MC MH Mξ γ a n) :
    (((1 - p : ℝ) : ℂ) • Mχ + (p : ℂ) • Mξ).IsHermitian := by
  unfold Matrix.IsHermitian
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, S.hχ.eq, S.hX.eq,
    RCLike.star_def, Complex.conj_ofReal]

lemma walk_ker_le (S : Setup Mχ MC MH Mξ γ a n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ι → ℂ)
    (hv : MC *ᵥ v = 0) :
    qf (((1 - p : ℝ) : ℂ) • Mχ + (p : ℂ) • Mξ) v ≤ (1 - (1 - p) * γ / n) * nsq v := by
  have hC : qf MC v = 0 := by rw [qf, hv, dotProduct_zero, Complex.zero_re]
  have hχ : qf Mχ v ≤ (1 - γ / n) * nsq v := by
    have := (le_abs_self _).trans (S.abs_E v)
    rw [qf_sub, hC, sub_zero] at this
    exact this
  have hξ : qf Mξ v ≤ nsq v := by
    rw [qf_proj S.hX S.hX2]; exact nsq_proj_le S.hX S.hX2 v
  have h1 := mul_le_mul_of_nonneg_left hχ (by linarith : (0 : ℝ) ≤ 1 - p)
  have h2 := mul_le_mul_of_nonneg_left hξ hp0
  rw [qf_add, qf_smul, qf_smul]
  refine (add_le_add h1 h2).trans_eq ?_
  ring

lemma walk_ge (S : Setup Mχ MC MH Mξ γ a n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (v : ι → ℂ) :
    -(1 - (1 - p) * γ / n) * nsq v ≤ qf (((1 - p : ℝ) : ℂ) • Mχ + (p : ℂ) • Mξ) v := by
  have hC : 0 ≤ qf MC v := by rw [qf_proj S.hC S.hC2]; exact nsq_nonneg _
  have hξ : 0 ≤ qf Mξ v := by rw [qf_proj S.hX S.hX2]; exact nsq_nonneg _
  have hχ : -((1 - γ / n) * nsq v) ≤ qf Mχ v := by
    have := (neg_le_neg (S.abs_E v)).trans (neg_abs_le _)
    rw [qf_sub] at this
    linarith
  have h1 := mul_le_mul_of_nonneg_left hχ (by linarith : (0 : ℝ) ≤ 1 - p)
  have h2 := mul_nonneg hp0 hξ
  have h3 := mul_nonneg hp0 (nsq_nonneg v)
  rw [qf_add, qf_smul, qf_smul]
  have e : -(1 - (1 - p) * γ / n) * nsq v = (1 - p) * -((1 - γ / n) * nsq v) - p * nsq v := by
    ring
  rw [e]
  linarith

end Walk

end QuantumHMMR.Dev.Spec
end
end

section
noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P45 MeasureTheory
open scoped Matrix ComplexOrder

open QuantumHMMR QuantumHMMR.Dev.Mom QuantumHMMR.Dev.Spec

theorem QuantumHMMR.chk_eigenvalue_count [∀ n, Fintype (Clifford.ProjectiveGroup n)]
    (G : Finset (Clifford.ProjectiveGroup 2)) (hG : IsCliffordGenSet G)
    (t : ℕ) (ht : 4 ≤ t) (γ a : ℝ) (hga : IsGapPair G t γ a) (A : ℕ) (hA : 1 ≤ A) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let p : ℝ := ((A * n ^ 2 : ℕ) : ℝ)⁻¹
      let M := balancedUnitaryMoment (stepLaw G n (A * n ^ 2)) t
      let MC := balancedUnitaryMoment (cliffordLaw n) t
      let θ : ℝ := 1 - (1 - p) * γ / n
      (∀ v, MC *ᵥ v = 0 → (star v ⬝ᵥ (M *ᵥ v)).re ≤ θ * (star v ⬝ᵥ v).re) ∧
      MC.rank ≤ Dt t ∧
      M.IsHermitian ∧
      (∀ hM : M.IsHermitian,
        (Finset.univ.filter fun i => θ < hM.eigenvalues i).card ≤ Dt t ∧
        ∀ i, hM.eigenvalues i < 0 → |hM.eigenvalues i| ≤ θ) ∧
      (M + (θ : ℂ) • (1 : Matrix ((Fin t → Qubits n) × (Fin t → Qubits n))
        ((Fin t → Qubits n) × (Fin t → Qubits n)) ℂ)).PosSemidef := by
  obtain ⟨hγ, ha, n₁, hgap⟩ := hga
  obtain ⟨n₂, hrank⟩ := (QuantumHMMR.lemma_4_2 G hG).2.1 t ht
  refine ⟨max (max (max n₁ 2) ⌈(4 + a) / γ⌉₊) n₂, fun n hn => ?_⟩
  intro p M MC θ
  have hn0 := le_trans (le_max_left _ _) hn
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn0
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn0
  have hbig : (4 + a) / γ ≤ n := (Nat.le_ceil _).trans
    (by exact_mod_cast le_trans (le_max_right _ _) hn0)
  obtain ⟨hp0, hp4, -, hm⟩ := arith hγ ha hA hn2 hbig
  change 0 < p at hp0
  change p ≤ 1 / 4 at hp4
  have hp0' : (0 : ℝ) ≤ p := hp0.le
  have hp1 : p ≤ 1 := by linarith
  have S := setup (t := t) hG hn2 (hgap n hn1).1 (hgap n hn1).2
  have hstep := (step_moment (t := t) hn2 ⟨_, hG.1⟩ (A * n ^ 2) hm).2
  set Mχ := balancedUnitaryMoment (chiLaw (n := n) G) t with hMχ
  set Mξ := balancedUnitaryMoment (xiLaw n) t with hMξ
  set MH := balancedUnitaryMoment (haarLaw n) t with hMH
  change M = ((1 - p : ℝ) : ℂ) • Mχ + (p : ℂ) • Mξ at hstep
  change Setup Mχ MC MH Mξ γ a n at S
  have hMherm : M.IsHermitian := hstep ▸ walk_herm S
  have hker : ∀ v, MC *ᵥ v = 0 → qf M v ≤ θ * nsq v := fun v hv =>
    hstep ▸ walk_ker_le S hp0' hp1 v hv
  have hlow : ∀ v, -θ * nsq v ≤ qf M v := fun v => hstep ▸ walk_ge S hp0' hp1 v
  have hrk : MC.rank ≤ Dt t :=
    (hrank n (le_trans (le_max_right _ _) hn)).le
  refine ⟨hker, hrk, hMherm, fun hM => ⟨?_, fun i hi => ?_⟩, ?_⟩
  · exact (card_gt_le_rank hM MC θ hker).trans hrk
  · have h := hlow (ev hM i)
    rw [qf_ev, nsq_ev, mul_one] at h
    rw [abs_of_neg hi]
    linarith
  · have hH : (M + (θ : ℂ) • (1 : Matrix ((Fin t → Qubits n) × (Fin t → Qubits n))
        ((Fin t → Qubits n) × (Fin t → Qubits n)) ℂ)).IsHermitian := by
      unfold Matrix.IsHermitian
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hMherm.eq,
        Matrix.conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, (hH.im_star_dotProduct_mulVec_self v).symm⟩
    change 0 ≤ qf (M + (θ : ℂ) • 1) v
    rw [qf_add, qf_smul]
    have h1 : qf (1 : Matrix ((Fin t → Qubits n) × (Fin t → Qubits n))
        ((Fin t → Qubits n) × (Fin t → Qubits n)) ℂ) v = nsq v := by
      rw [qf, Matrix.one_mulVec, nsq]
    rw [h1]
    have := hlow v
    linarith

end

end

theorem solution : type_of% @QuantumHMMR.chk_eigenvalue_count := @QuantumHMMR.chk_eigenvalue_count
