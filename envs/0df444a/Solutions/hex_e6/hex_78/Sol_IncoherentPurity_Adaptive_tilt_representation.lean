-- Prove2me | solution 1 for IncoherentPurity.Adaptive.tilt_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:04:38.938274+00:00
-- url     : https://prove2.me/submissions/6dbb1f83-dae2-4da4-a6e4-375a1b45ad7e

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

variable {d : ℕ}

/-! ## Linear algebra -/

/-- coordinates of an operator in the encoding basis -/
def aux_tr_coord (E : Encoding d) (ρ : Op d) : Vec (gaussDim d) := fun i => (ρ * E.basis i).trace.re

theorem aux_tr_smul_re (r : ℝ) (M : Op d) : ((r • M).trace).re = r * M.trace.re := by
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

theorem aux_tr_coord_sum (E : Encoding d) (θ : Vec (gaussDim d)) (j : Fin (gaussDim d)) :
    ((∑ i, θ i • E.basis i) * E.basis j).trace.re = θ j := by
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.smul_mul, aux_tr_smul_re, E.orthonormal]
  simp

theorem aux_tr_coord_scalar (E : Encoding d) (r : ℝ) (j : Fin (gaussDim d)) :
    ((r • (1 : Op d)) * E.basis j).trace.re = 0 := by
  rw [Matrix.smul_mul, Matrix.one_mul, aux_tr_smul_re, E.traceless]; simp

theorem aux_tr_coord_encoded (E : Encoding d) (θ : Vec (gaussDim d)) :
    aux_tr_coord E (encoded E θ) = θ := by
  funext j
  simp only [aux_tr_coord, encoded, perturbation, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
    aux_tr_coord_scalar, aux_tr_coord_sum, zero_add]

theorem aux_tr_decomp (hd : 0 < d) (E : Encoding d) (ρ : State d) :
    ρ.val = (1/(d:ℝ)) • (1 : Op d) + ∑ i, aux_tr_coord E ρ.val i • E.basis i := by
  have hH : (ρ.val - (1/(d:ℝ)) • (1 : Op d)).IsHermitian :=
    ρ.2.1.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all _))
  have hT : (ρ.val - (1/(d:ℝ)) • (1 : Op d)).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, ρ.2.2]
    have : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp [Complex.ext_iff, this]
  obtain ⟨θ, hθ⟩ := E.spanning _ hH hT
  have hc : aux_tr_coord E ρ.val = θ := by
    funext j
    have : ρ.val = (1/(d:ℝ)) • (1 : Op d) + ∑ i, θ i • E.basis i := by rw [← hθ]; abel
    simp only [aux_tr_coord]
    rw [this, Matrix.add_mul, Matrix.trace_add, Complex.add_re, aux_tr_coord_scalar, aux_tr_coord_sum,
      zero_add]
  rw [hc, ← hθ]; abel

theorem aux_tr_lin (hd : 0 < d) (E : Encoding d) (ρ : State d) (F : Op d) :
    (ρ.val * F).trace.re = F.trace.re / d + ∑ i, aux_tr_coord E ρ.val i * (E.basis i * F).trace.re := by
  conv_lhs => rw [aux_tr_decomp hd E ρ]
  rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.smul_mul, Matrix.one_mul, aux_tr_smul_re]
  ring

/-- the trace pairing of a state with `1 + perturbation E c` -/
theorem aux_tr_pair (E : Encoding d) (ρ : State d) (c : Vec (gaussDim d)) :
    (ρ.val * (1 + perturbation E c)).trace.re = 1 + ∑ i, aux_tr_coord E ρ.val i * c i := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re, ρ.2.2, perturbation,
    Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.mul_smul, aux_tr_smul_re, Complex.one_re]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [aux_tr_coord]; ring

/-! pure-state decomposition of a Hermitian matrix -/

def aux_tr_u {B : Op d} (hB : B.IsHermitian) (k : Fin d) : Fin d → ℂ :=
  fun a => (hB.eigenvectorUnitary : Op d) a k

theorem aux_tr_herm_decomp {B : Op d} (hB : B.IsHermitian) :
    B = ∑ k, (hB.eigenvalues k : ℂ) • outer (aux_tr_u hB k) := by
  conv_lhs => rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext a b
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, outer,
    aux_tr_u, Function.comp_apply, Matrix.star_apply, smul_eq_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp [RCLike.ofReal, Complex.ofReal]; ring

theorem aux_tr_u_norm {B : Op d} (hB : B.IsHermitian) (k : Fin d) :
    (outer (aux_tr_u hB k)).trace = 1 := by
  have h : star (hB.eigenvectorUnitary : Op d) * (hB.eigenvectorUnitary : Op d) = 1 :=
    Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2
  have := congrFun (congrFun h k) k
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
  rw [← this]
  simp only [Matrix.trace, Matrix.diag, outer, aux_tr_u]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring

def aux_tr_pure {B : Op d} (hB : B.IsHermitian) (k : Fin d) : State d :=
  ⟨outer (aux_tr_u hB k), posSemidef_vecMulVec_self_star _, aux_tr_u_norm hB k⟩

theorem aux_tr_herm_pair {B : Op d} (hB : B.IsHermitian) (F : Op d) :
    (B * F).trace.re = ∑ k, hB.eigenvalues k * ((aux_tr_pure hB k).val * F).trace.re := by
  conv_lhs => rw [aux_tr_herm_decomp hB]
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

theorem aux_tr_eig_sum {B : Op d} (hB : B.IsHermitian) : ∑ k, hB.eigenvalues k = B.trace.re := by
  rw [hB.trace_eq_sum_eigenvalues]; simp [Complex.re_sum]

theorem aux_tr_outer_pair (v : Fin d → ℂ) (F : Op d) :
    (outer v * F).trace = star v ⬝ᵥ (F *ᵥ v) := by
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp; ring

theorem aux_tr_state_psd_nonneg (ρ : State d) (F : Op d) (hF : F.PosSemidef) :
    0 ≤ (ρ.val * F).trace.re := by
  rw [aux_tr_herm_pair ρ.2.1.isHermitian]
  refine Finset.sum_nonneg (fun k _ => mul_nonneg (ρ.2.1.eigenvalues_nonneg k) ?_)
  show 0 ≤ (outer (aux_tr_u _ k) * F).trace.re
  rw [aux_tr_outer_pair]
  exact (Complex.nonneg_iff.mp (hF.dotProduct_mulVec_nonneg _)).1

/-! ## Core: one step of the protocol -/

section core
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem aux_tr_K1 (M : X → POVM d Y) (κ : State d → Kernel X Y)
    (hκ : ∀ ρ h, κ ρ h = (M h).born ρ) (ρ : State d) (h : X) (A : Set Y) (hA : MeasurableSet A) :
    (κ ρ h A).toReal = (ρ.val * (M h).effect A).trace.re := by
  rw [hκ, (M h).born_eq ρ A hA, ENNReal.toReal_ofReal (aux_tr_state_psd_nonneg ρ _ ((M h).positive A hA))]

theorem aux_tr_K2 (hd : 0 < d) (μ : Measure X) [IsProbabilityMeasure μ] (M : X → POVM d Y)
    (κ : State d → Kernel X Y) [∀ ρ, IsMarkovKernel (κ ρ)]
    (hκ : ∀ ρ h, κ ρ h = (M h).born ρ) (ρ₀ : State d) (hρ₀ : ρ₀.val = (1 / (d : ℝ)) • (1 : Op d))
    (ρ : State d) : μ ⊗ₘ κ ρ ≪ μ ⊗ₘ κ ρ₀ := by
  refine Measure.AbsolutelyContinuous.mk (fun S hS h0 => ?_)
  rw [Measure.compProd_apply hS] at h0 ⊢
  have hm : Measurable (fun h => κ ρ₀ h (Prod.mk h ⁻¹' S)) := Kernel.measurable_kernel_prodMk_left hS
  rw [lintegral_eq_zero_iff hm] at h0
  refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)).mpr ?_
  filter_upwards [h0] with h hh
  simp only [Pi.zero_apply] at hh ⊢
  have hA : MeasurableSet (Prod.mk h ⁻¹' S) := measurable_prodMk_left hS
  set F := (M h).effect (Prod.mk h ⁻¹' S)
  have hF := (M h).positive _ hA
  rw [hκ, (M h).born_eq ρ₀ _ hA, hρ₀, Matrix.smul_mul, Matrix.one_mul, aux_tr_smul_re,
    ENNReal.ofReal_eq_zero] at hh
  have hdpos : (0:ℝ) < 1 / d := by have : (0:ℝ) < d := by exact_mod_cast hd
                                   positivity
  have htr := Complex.nonneg_iff.mp hF.trace_nonneg
  have hre : F.trace.re = 0 := by nlinarith [htr.1]
  have hF0 : F = 0 := hF.trace_eq_zero_iff.mp (Complex.ext hre htr.2.symm)
  rw [hκ, (M h).born_eq ρ _ hA]
  show ENNReal.ofReal ((ρ.val * F).trace.re) = 0
  rw [hF0]; simp

/-- the finitely many pure states and weights decomposing the basis -/
abbrev aux_tr_sig (E : Encoding d) (i : Fin (gaussDim d)) (k : Fin d) : State d :=
  aux_tr_pure (E.hermitian i) k
abbrev aux_tr_lam (E : Encoding d) (i : Fin (gaussDim d)) (k : Fin d) : ℝ :=
  (E.hermitian i).eigenvalues k

theorem aux_tr_point (hd : 0 < d) (E : Encoding d) (ρ₀ : State d)
    (hρ₀ : ρ₀.val = (1 / (d : ℝ)) • (1 : Op d)) (ρ : State d) (F : Op d) :
    (ρ.val * F).trace.re = (ρ₀.val * F).trace.re +
      ∑ i, aux_tr_coord E ρ.val i * ∑ k, aux_tr_lam E i k * ((aux_tr_sig E i k).val * F).trace.re := by
  rw [aux_tr_lin hd E ρ F, hρ₀, Matrix.smul_mul, Matrix.one_mul, aux_tr_smul_re]
  congr 1
  · ring
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [aux_tr_herm_pair (E.hermitian i)]

theorem aux_tr_toReal_eq_integral (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y)
    [IsMarkovKernel κ] (S : Set (X × Y)) (hS : MeasurableSet S) :
    ((μ ⊗ₘ κ) S).toReal = ∫ h, (κ h (Prod.mk h ⁻¹' S)).toReal ∂μ := by
  rw [Measure.compProd_apply hS, integral_toReal (Kernel.measurable_kernel_prodMk_left hS).aemeasurable
    (Filter.Eventually.of_forall (fun h => measure_lt_top _ _))]

theorem aux_tr_section_int (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y)
    [IsMarkovKernel κ] (S : Set (X × Y)) (hS : MeasurableSet S) :
    Integrable (fun h => (κ h (Prod.mk h ⁻¹' S)).toReal) μ := by
  refine Integrable.of_bound (C := 1)
    (Kernel.measurable_kernel_prodMk_left hS).ennreal_toReal.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun h => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem aux_tr_K3 (hd : 0 < d) (E : Encoding d) (μ : Measure X) [IsProbabilityMeasure μ]
    (M : X → POVM d Y) (κ : State d → Kernel X Y) [∀ ρ, IsMarkovKernel (κ ρ)]
    (hκ : ∀ ρ h, κ ρ h = (M h).born ρ) (ρ₀ : State d) (hρ₀ : ρ₀.val = (1 / (d : ℝ)) • (1 : Op d))
    (ρ : State d) (S : Set (X × Y)) (hS : MeasurableSet S) :
    ((μ ⊗ₘ κ ρ) S).toReal = ((μ ⊗ₘ κ ρ₀) S).toReal +
      ∑ i, aux_tr_coord E ρ.val i * ∑ k, aux_tr_lam E i k * ((μ ⊗ₘ κ (aux_tr_sig E i k)) S).toReal := by
  simp only [aux_tr_toReal_eq_integral μ _ S hS]
  have hpt : ∀ h, (κ ρ h (Prod.mk h ⁻¹' S)).toReal = (κ ρ₀ h (Prod.mk h ⁻¹' S)).toReal +
      ∑ i, aux_tr_coord E ρ.val i * ∑ k, aux_tr_lam E i k *
        (κ (aux_tr_sig E i k) h (Prod.mk h ⁻¹' S)).toReal := by
    intro h
    have hA : MeasurableSet (Prod.mk h ⁻¹' S) := measurable_prodMk_left hS
    simp only [aux_tr_K1 M κ hκ _ h _ hA]
    exact aux_tr_point hd E ρ₀ hρ₀ ρ _
  simp only [hpt]
  have hI := fun σ => aux_tr_section_int μ (κ σ) S hS
  rw [integral_add (hI _) (integrable_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun k _ => (hI _).const_mul _)).const_mul _))]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun k _ => (hI _).const_mul _)).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_const_mul, integral_finsetSum _ (fun k _ => (hI _).const_mul _)]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [integral_const_mul]

end core

section core2
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (hd : 0 < d) (E : Encoding d) (μ : Measure X) [IsProbabilityMeasure μ]
  (M : X → POVM d Y) (κ : State d → Kernel X Y) [∀ ρ, IsMarkovKernel (κ ρ)]
  (hκ : ∀ ρ h, κ ρ h = (M h).born ρ) (ρ₀ : State d) (hρ₀ : ρ₀.val = (1 / (d : ℝ)) • (1 : Op d))

/-- raw density coordinates -/
def aux_tr_c0 : X × Y → Vec (gaussDim d) := fun z i =>
  ∑ k, aux_tr_lam E i k * ((μ ⊗ₘ κ (aux_tr_sig E i k)).rnDeriv (μ ⊗ₘ κ ρ₀) z).toReal

omit [IsProbabilityMeasure μ] [∀ ρ, IsMarkovKernel (κ ρ)] in
theorem aux_tr_c0_meas : Measurable (aux_tr_c0 E μ κ ρ₀) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  exact Finset.measurable_sum _ (fun _ _ =>
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.const_mul _)

theorem aux_tr_c0_int (i : Fin (gaussDim d)) :
    Integrable (fun z => aux_tr_c0 E μ κ ρ₀ z i) (μ ⊗ₘ κ ρ₀) :=
  integrable_finsetSum _ (fun _ _ => (Measure.integrable_toReal_rnDeriv).const_mul _)

theorem aux_tr_dens_int (θ : Vec (gaussDim d)) :
    Integrable (fun z => 1 + ∑ i, θ i * aux_tr_c0 E μ κ ρ₀ z i) (μ ⊗ₘ κ ρ₀) :=
  (integrable_const 1).add (integrable_finsetSum _ (fun i _ => (aux_tr_c0_int E μ κ ρ₀ i).const_mul _))

include hd hκ hρ₀ in
theorem aux_tr_K4 (ρ : State d) (S : Set (X × Y)) (hS : MeasurableSet S) :
    ((μ ⊗ₘ κ ρ) S).toReal =
      ∫ z in S, (1 + ∑ i, aux_tr_coord E ρ.val i * aux_tr_c0 E μ κ ρ₀ z i) ∂(μ ⊗ₘ κ ρ₀) := by
  rw [aux_tr_K3 hd E μ M κ hκ ρ₀ hρ₀ ρ S hS]
  have hI := fun i => (aux_tr_c0_int E μ κ ρ₀ i).integrableOn (s := S)
  rw [integral_add (integrable_const 1) (integrable_finsetSum _ (fun i _ => (hI i).const_mul _)),
    integral_finsetSum _ (fun i _ => (hI i).const_mul _)]
  congr 1
  · simp [measureReal_def]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_const_mul]
    congr 1
    simp only [aux_tr_c0]
    rw [integral_finsetSum _ (fun k _ => ((Measure.integrable_toReal_rnDeriv).const_mul _).integrableOn)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, Measure.setIntegral_toReal_rnDeriv (aux_tr_K2 hd μ M κ hκ ρ₀ hρ₀ _) S,
      measureReal_def]

include hd hκ hρ₀ in
theorem aux_tr_K5 (ρ : State d) :
    ∀ᵐ z ∂(μ ⊗ₘ κ ρ₀), 0 ≤ 1 + ∑ i, aux_tr_coord E ρ.val i * aux_tr_c0 E μ κ ρ₀ z i := by
  refine ae_nonneg_of_forall_setIntegral_nonneg (aux_tr_dens_int E μ κ ρ₀ _) (fun S hS _ => ?_)
  rw [← aux_tr_K4 hd E μ M κ hκ ρ₀ hρ₀ ρ S hS]
  exact ENNReal.toReal_nonneg

/-- the normalized pure state along a nonzero vector -/
def aux_tr_vstate (x : Fin d → ℂ) (hx : x ≠ 0) : State d :=
  ⟨(1 / (∑ a, Complex.normSq (x a)) : ℝ) • outer x, by
    have hpos : 0 < ∑ a, Complex.normSq (x a) := by
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (Complex.normSq_pos.mpr ha)
        (Finset.single_le_sum (f := fun a => Complex.normSq (x a)) (fun _ _ => Complex.normSq_nonneg _)
          (Finset.mem_univ a))
    refine ⟨(posSemidef_vecMulVec_self_star x).smul (by positivity), ?_⟩
    rw [Matrix.trace_smul]
    have : (outer x).trace = ((∑ a, Complex.normSq (x a) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, outer]
      push_cast
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact Complex.mul_conj (x a)
    rw [this, Complex.real_smul, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ hpos.ne']
    simp⟩

theorem aux_tr_vstate_pair (x : Fin d → ℂ) (hx : x ≠ 0) (F : Op d) :
    ((aux_tr_vstate x hx).val * F).trace.re =
      (1 / (∑ a, Complex.normSq (x a))) * (star x ⬝ᵥ (F *ᵥ x)).re := by
  show (((1 / (∑ a, Complex.normSq (x a)) : ℝ) • outer x) * F).trace.re = _
  rw [Matrix.smul_mul, aux_tr_smul_re, aux_tr_outer_pair]

theorem aux_tr_pert_herm (c : Vec (gaussDim d)) : (1 + perturbation E c).IsHermitian :=
  isHermitian_one.add (isSelfAdjoint_sum _ (fun i _ => (E.hermitian i).smul (IsSelfAdjoint.all (c i))))

theorem aux_tr_psd_of (c : Vec (gaussDim d))
    (h : ∀ x : Fin d → ℂ, 0 ≤ (star x ⬝ᵥ ((1 + perturbation E c) *ᵥ x)).re) :
    (1 + perturbation E c).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (aux_tr_pert_herm E c) (fun x => ?_)
  have him := (aux_tr_pert_herm E c).im_star_dotProduct_mulVec_self x
  exact Complex.nonneg_iff.mpr ⟨h x, by simpa using him.symm⟩

include hd hκ hρ₀ in
theorem aux_tr_K6 : ∀ᵐ z ∂(μ ⊗ₘ κ ρ₀), (1 + perturbation E (aux_tr_c0 E μ κ ρ₀ z)).PosSemidef := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (Fin d → ℂ)
  have := hQc.to_subtype
  have hall : ∀ᵐ z ∂(μ ⊗ₘ κ ρ₀), ∀ x : Q,
      0 ≤ (star (x : Fin d → ℂ) ⬝ᵥ ((1 + perturbation E (aux_tr_c0 E μ κ ρ₀ z)) *ᵥ x)).re := by
    rw [ae_all_iff]
    intro x
    by_cases hx : (x : Fin d → ℂ) = 0
    · exact Filter.Eventually.of_forall (fun z => by simp [hx])
    · filter_upwards [aux_tr_K5 hd E μ M κ hκ ρ₀ hρ₀ (aux_tr_vstate x hx)] with z hz
      rw [← aux_tr_pair, aux_tr_vstate_pair] at hz
      have hpos : 0 < 1 / ∑ a, Complex.normSq ((x : Fin d → ℂ) a) := by
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
        have := lt_of_lt_of_le (Complex.normSq_pos.mpr ha)
          (Finset.single_le_sum (f := fun a => Complex.normSq ((x : Fin d → ℂ) a))
            (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a))
        positivity
      exact nonneg_of_mul_nonneg_right (by linarith) hpos
  filter_upwards [hall] with z hz
  refine aux_tr_psd_of E _ (fun x => ?_)
  set Mz := 1 + perturbation E (aux_tr_c0 E μ κ ρ₀ z)
  have hcl : IsClosed {x : Fin d → ℂ | 0 ≤ (star x ⬝ᵥ (Mz *ᵥ x)).re} := by
    refine isClosed_le continuous_const ?_
    refine Complex.continuous_re.comp ?_
    exact continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hsub : Q ⊆ {x : Fin d → ℂ | 0 ≤ (star x ⬝ᵥ (Mz *ᵥ x)).re} := fun x hx => hz ⟨x, hx⟩
  have := hcl.closure_subset_iff.mpr hsub
  rw [hQd.closure_eq] at this
  exact this (Set.mem_univ x)

/-- the PSD-type coordinate vectors -/
def aux_tr_Kset (E : Encoding d) : Set (Vec (gaussDim d)) := {v | (1 + perturbation E v).PosSemidef}

omit hd in
theorem aux_tr_Kset_meas : MeasurableSet (aux_tr_Kset E) := by
  have : aux_tr_Kset E = ⋂ x : Fin d → ℂ, {v | 0 ≤ (star x ⬝ᵥ ((1 + perturbation E v) *ᵥ x)).re} := by
    ext v
    simp only [aux_tr_Kset, Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h x => (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1, aux_tr_psd_of E v⟩
  rw [this]
  refine IsClosed.measurableSet (isClosed_iInter (fun x => isClosed_le continuous_const ?_))
  refine Complex.continuous_re.comp (continuous_const.dotProduct (Continuous.matrix_mulVec ?_ continuous_const))
  refine continuous_const.add ?_
  unfold perturbation
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

open Classical in
/-- the corrected density coordinates -/
def aux_tr_cf : X × Y → Vec (gaussDim d) := fun z =>
  if aux_tr_c0 E μ κ ρ₀ z ∈ aux_tr_Kset E then aux_tr_c0 E μ κ ρ₀ z else 0

omit [IsProbabilityMeasure μ] [∀ ρ, IsMarkovKernel (κ ρ)] in
theorem aux_tr_cf_meas : Measurable (aux_tr_cf E μ κ ρ₀) :=
  Measurable.ite (aux_tr_c0_meas E μ κ ρ₀ (aux_tr_Kset_meas E)) (aux_tr_c0_meas E μ κ ρ₀) measurable_const

omit [IsProbabilityMeasure μ] [∀ ρ, IsMarkovKernel (κ ρ)] in
theorem aux_tr_cf_psd (z : X × Y) : (1 + perturbation E (aux_tr_cf E μ κ ρ₀ z)).PosSemidef := by
  unfold aux_tr_cf
  split_ifs with h
  · exact h
  · simpa [perturbation] using (PosSemidef.one : (1 : Op d).PosSemidef)

include hd hκ hρ₀ in
theorem aux_tr_cf_ae : aux_tr_cf E μ κ ρ₀ =ᵐ[μ ⊗ₘ κ ρ₀] aux_tr_c0 E μ κ ρ₀ := by
  filter_upwards [aux_tr_K6 hd E μ M κ hκ ρ₀ hρ₀] with z hz
  simp only [aux_tr_cf]
  rw [if_pos (show aux_tr_c0 E μ κ ρ₀ z ∈ aux_tr_Kset E from hz)]

include hd hκ hρ₀ in
theorem aux_tr_K9 (θ : Vec (gaussDim d))
    (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)) :
    μ ⊗ₘ κ ⟨encoded E θ, hρ⟩ =
      (μ ⊗ₘ κ ρ₀).withDensity (fun z => ENNReal.ofReal (1 + dot (aux_tr_cf E μ κ ρ₀ z) θ)) := by
  ext S hS
  rw [withDensity_apply _ hS, ← ENNReal.ofReal_toReal (measure_ne_top _ S),
    aux_tr_K4 hd E μ M κ hκ ρ₀ hρ₀ _ S hS]
  have hcoord : aux_tr_coord E (⟨encoded E θ, hρ⟩ : State d).val = θ := aux_tr_coord_encoded E θ
  rw [hcoord, ofReal_integral_eq_lintegral_ofReal (aux_tr_dens_int E μ κ ρ₀ θ).integrableOn
    (ae_restrict_of_ae (by simpa [hcoord] using aux_tr_K5 hd E μ M κ hκ ρ₀ hρ₀ ⟨encoded E θ, hρ⟩))]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [aux_tr_cf_ae hd E μ M κ hκ ρ₀ hρ₀] with z hz
  rw [hz, dot]
  congr 2
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

include hd hκ hρ₀ in
theorem aux_tr_K10 (g : X → ℝ) (hg : Measurable g) (hb : ∀ h, |g h| ≤ 1) (i : Fin (gaussDim d)) :
    ∫ z, g z.1 * aux_tr_cf E μ κ ρ₀ z i ∂(μ ⊗ₘ κ ρ₀) = 0 := by
  have h1 : (fun z => g z.1 * aux_tr_cf E μ κ ρ₀ z i) =ᵐ[μ ⊗ₘ κ ρ₀]
      (fun z => ∑ k, aux_tr_lam E i k *
        (((μ ⊗ₘ κ (aux_tr_sig E i k)).rnDeriv (μ ⊗ₘ κ ρ₀) z).toReal * g z.1)) := by
    filter_upwards [aux_tr_cf_ae hd E μ M κ hκ ρ₀ hρ₀] with z hz
    rw [hz, aux_tr_c0, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hgi : ∀ ν : Measure (X × Y), IsFiniteMeasure ν → Integrable (fun z : X × Y => g z.1) ν := by
    intro ν _
    exact Integrable.of_bound (C := 1) (hg.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => by rw [Real.norm_eq_abs]; exact hb _))
  have hac := fun k => aux_tr_K2 hd μ M κ hκ ρ₀ hρ₀ (aux_tr_sig E i k)
  rw [integral_congr_ae h1, integral_finsetSum _ (fun k _ =>
    ((integrable_toReal_rnDeriv_mul_iff (hac k)).mpr (hgi _ inferInstance)).const_mul _)]
  have h2 : ∀ k, ∫ z, ((μ ⊗ₘ κ (aux_tr_sig E i k)).rnDeriv (μ ⊗ₘ κ ρ₀) z).toReal * g z.1 ∂(μ ⊗ₘ κ ρ₀)
      = ∫ h, g h ∂μ := by
    intro k
    rw [integral_toReal_rnDeriv_mul (hac k)]
    have hfst : (μ ⊗ₘ κ (aux_tr_sig E i k)).map Prod.fst = μ := Measure.fst_compProd μ _
    conv_rhs => rw [← hfst]
    rw [integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  simp only [integral_const_mul, h2]
  rw [← Finset.sum_mul, aux_tr_eig_sum, E.traceless]
  simp

end core2

/-! ## Protocol plumbing -/

section plumbing
variable (P : Protocol d)

def aux_tr_upd (t : ℕ) (z : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) :
    P.Seed × (ℕ → (Unit ⊕ P.Outcome)) :=
  (z.1.1, fun i => if i = t then Sum.inr z.2 else z.1.2 i)

def aux_tr_trunc (s : ℕ) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) :=
  (h.1, fun i => if i < s then h.2 i else Sum.inl ())

theorem aux_tr_upd_meas (t : ℕ) : Measurable (aux_tr_upd P t) := by
  unfold aux_tr_upd
  refine (measurable_fst.comp measurable_fst).prodMk ?_
  refine measurable_pi_lambda _ (fun i => ?_)
  by_cases hi : i = t
  · simp only [hi, if_true]; exact measurable_inr.comp measurable_snd
  · simp only [hi, if_false]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)

theorem aux_tr_trunc_meas (s : ℕ) : Measurable (aux_tr_trunc P s) := by
  unfold aux_tr_trunc
  refine measurable_fst.prodMk (measurable_pi_lambda _ (fun i => ?_))
  by_cases hi : i < s
  · simp only [hi, if_true]; exact (measurable_pi_apply i).comp measurable_snd
  · simp only [hi, if_false]; exact measurable_const

theorem aux_tr_trunc_trunc {a b : ℕ} (hab : a ≤ b) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    aux_tr_trunc P a (aux_tr_trunc P b h) = aux_tr_trunc P a h := by
  unfold aux_tr_trunc
  refine Prod.ext rfl (funext (fun i => ?_))
  by_cases hi : i < a
  · simp [hi, show i < b by omega]
  · simp [hi]

theorem aux_tr_trunc_upd {a N : ℕ} (haN : a ≤ N) (z : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) :
    aux_tr_trunc P a (aux_tr_upd P N z) = aux_tr_trunc P a z.1 := by
  unfold aux_tr_trunc aux_tr_upd
  refine Prod.ext rfl (funext (fun i => ?_))
  by_cases hi : i < a
  · simp [hi, show i ≠ N by omega]
  · simp [hi]

def aux_tr_κ (t : ℕ) (ρ : State d) : Kernel (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) P.Outcome :=
  (P.step t).comap (fun h => (ρ, h)) (measurable_const.prodMk measurable_id)

instance aux_tr_κ_markov (t : ℕ) (ρ : State d) : IsMarkovKernel (aux_tr_κ P t ρ) := by
  have := P.step_markov t
  unfold aux_tr_κ; infer_instance

theorem aux_tr_κ_born (t : ℕ) (ρ : State d) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    aux_tr_κ P t ρ h = (P.measurement t h).born ρ := by
  simp only [aux_tr_κ, Kernel.comap_apply]; exact P.step_eq t ρ h

theorem aux_tr_G1 (ρ : State d) (t : ℕ) [IsProbabilityMeasure (transcriptLaw P ρ t)] :
    transcriptLaw P ρ (t+1) = (transcriptLaw P ρ t ⊗ₘ aux_tr_κ P t ρ).map (aux_tr_upd P t) := by
  have hU := aux_tr_upd_meas P t
  have hK : Measurable (fun h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) =>
      (P.step t (ρ,h)).map (fun y => (h.1, fun i => if i = t then Sum.inr y else h.2 i))) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    have : (fun h : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) =>
        (P.step t (ρ,h)).map (fun y => (h.1, fun i => if i = t then Sum.inr y else h.2 i)) s) =
        fun h => aux_tr_κ P t ρ h (Prod.mk h ⁻¹' (aux_tr_upd P t ⁻¹' s)) := by
      funext h
      have hu : Measurable (fun y => (h.1, fun i => if i = t then Sum.inr y else h.2 i)) :=
        hU.comp measurable_prodMk_left
      rw [Measure.map_apply hu hs]; rfl
    rw [this]
    exact Kernel.measurable_kernel_prodMk_left (hU hs)
  ext A hA
  rw [Measure.map_apply hU hA, Measure.compProd_apply (hU hA)]
  show (transcriptLaw P ρ t).bind _ A = _
  rw [Measure.bind_apply hA hK.aemeasurable]
  refine lintegral_congr (fun h => ?_)
  have hu : Measurable (fun y => (h.1, fun i => if i = t then Sum.inr y else h.2 i)) :=
    hU.comp measurable_prodMk_left
  rw [Measure.map_apply hu hA]; rfl

instance aux_tr_T_prob (ρ : State d) (t : ℕ) : IsProbabilityMeasure (transcriptLaw P ρ t) := by
  induction t with
  | zero =>
    have := P.seed_probability
    exact Measure.isProbabilityMeasure_map (measurable_id.prodMk measurable_const).aemeasurable
  | succ t ih =>
    rw [aux_tr_G1 P ρ t]
    exact Measure.isProbabilityMeasure_map (aux_tr_upd_meas P t).aemeasurable

theorem aux_tr_aeFst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] {p : X → Prop}
    (hp : ∀ᵐ h ∂μ, p h) : ∀ᵐ z ∂(μ ⊗ₘ κ), p z.1 := by
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  rw [← hfst] at hp
  exact ae_of_ae_map measurable_fst.aemeasurable hp

def aux_tr_Z (t : ℕ) : Set (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :=
  ⋂ i, ⋂ (_ : t ≤ i), (fun h => h.2 i) ⁻¹' Set.range Sum.inl

theorem aux_tr_Z_meas (t : ℕ) : MeasurableSet (aux_tr_Z P t) :=
  MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun _ =>
    ((measurable_pi_apply i).comp measurable_snd) measurableSet_range_inl))

theorem aux_tr_Z_trunc (t : ℕ) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) (hh : h ∈ aux_tr_Z P t) :
    aux_tr_trunc P t h = h := by
  unfold aux_tr_trunc
  refine Prod.ext rfl (funext (fun i => ?_))
  by_cases hi : i < t
  · simp [hi]
  · simp only [hi, if_false]
    have : h.2 i ∈ Set.range Sum.inl := by
      simp only [aux_tr_Z, Set.mem_iInter] at hh; exact hh i (by omega)
    obtain ⟨u, hu⟩ := this
    rw [← hu]

theorem aux_tr_G2 (ρ : State d) (t : ℕ) : ∀ᵐ h ∂transcriptLaw P ρ t, h ∈ aux_tr_Z P t := by
  induction t with
  | zero =>
    show ∀ᵐ h ∂(P.seedLaw.map (fun r => (r, fun _ => (Sum.inl () : Unit ⊕ P.Outcome)))), _
    have hm : Measurable (fun r : P.Seed => (r, fun _ : ℕ => (Sum.inl () : Unit ⊕ P.Outcome))) :=
      measurable_id.prodMk measurable_const
    rw [ae_map_iff (p := fun h => h ∈ aux_tr_Z P 0) hm.aemeasurable (aux_tr_Z_meas P 0)]
    refine Filter.Eventually.of_forall (fun r => ?_)
    simp [aux_tr_Z]
  | succ t ih =>
    rw [aux_tr_G1 P ρ t, ae_map_iff (p := fun h => h ∈ aux_tr_Z P (t+1))
      (aux_tr_upd_meas P t).aemeasurable (aux_tr_Z_meas P (t+1))]
    filter_upwards [aux_tr_aeFst _ (aux_tr_κ P t ρ) ih] with z hz
    simp only [aux_tr_Z, Set.mem_iInter, Set.mem_preimage, aux_tr_upd] at hz ⊢
    intro i hi
    rw [if_neg (by omega)]
    exact hz i (by omega)

theorem aux_tr_G3 (ρ : State d) (s : ℕ) : ∀ N, s ≤ N →
    (transcriptLaw P ρ N).map (aux_tr_trunc P s) = transcriptLaw P ρ s := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Measure.map_congr (g := id) ?_, Measure.map_id]
    filter_upwards [aux_tr_G2 P ρ s] with h hh
    exact aux_tr_Z_trunc P s h hh
  | succ N hsN ih =>
    rw [aux_tr_G1 P ρ N, Measure.map_map (aux_tr_trunc_meas P s) (aux_tr_upd_meas P N)]
    have : aux_tr_trunc P s ∘ aux_tr_upd P N = aux_tr_trunc P s ∘ Prod.fst := by
      funext z; exact aux_tr_trunc_upd P hsN z
    rw [this, ← Measure.map_map (aux_tr_trunc_meas P s) measurable_fst,
      show ((transcriptLaw P ρ N ⊗ₘ aux_tr_κ P N ρ).map Prod.fst) = transcriptLaw P ρ N from
        Measure.fst_compProd _ _, ih]

end plumbing

theorem aux_tr_G4 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    [SFinite μ] (κ : Kernel X Y) [IsMarkovKernel κ] (F : X → ℝ≥0∞) (hF : Measurable F) :
    (μ.withDensity F) ⊗ₘ κ = (μ ⊗ₘ κ).withDensity (fun z => F z.1) := by
  ext S hS
  rw [Measure.compProd_apply hS, withDensity_apply _ hS,
    lintegral_withDensity_eq_lintegral_mul _ hF (Kernel.measurable_kernel_prodMk_left hS),
    ← lintegral_indicator hS,
    Measure.lintegral_compProd (f := S.indicator (fun z : X × Y => F z.1))
      ((hF.comp measurable_fst).indicator hS)]
  refine lintegral_congr (fun h => ?_)
  have : (fun y => S.indicator (fun z : X × Y => F z.1) (h, y)) =
      fun y => F h * (Prod.mk h ⁻¹' S).indicator 1 y := by
    funext y
    by_cases hy : (h, y) ∈ S
    · simp [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ Prod.mk h ⁻¹' S from hy)]
    · simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ Prod.mk h ⁻¹' S from hy)]
  rw [this, lintegral_const_mul _ (measurable_one.indicator (measurable_prodMk_left hS)),
    lintegral_indicator_one (measurable_prodMk_left hS)]
  rfl

theorem aux_tr_G5 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X)
    (U : X → Y) (hU : Measurable U) (F : Y → ℝ≥0∞) (hF : Measurable F) :
    (ν.withDensity (fun x => F (U x))).map U = (ν.map U).withDensity F := by
  ext A hA
  rw [Measure.map_apply hU hA, withDensity_apply _ (hU hA), withDensity_apply _ hA,
    setLIntegral_map hA hF hU]

/-! ## Assembly -/

section assembly
variable (hd : 0 < d) (E : Encoding d) (P : Protocol d) (ρ₀ : State d)
  (hρ₀ : ρ₀.val = (1 / (d : ℝ)) • (1 : Op d)) (x₀ : P.Outcome)

def aux_tr_out (t : ℕ) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : P.Outcome :=
  Sum.elim (fun _ => x₀) id (h.2 t)

theorem aux_tr_out_meas (t : ℕ) : Measurable (aux_tr_out P x₀ t) :=
  (Measurable.sumElim measurable_const measurable_id).comp ((measurable_pi_apply t).comp measurable_snd)

def aux_tr_C (t : ℕ) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : Vec (gaussDim d) :=
  aux_tr_cf E (transcriptLaw P ρ₀ t) (aux_tr_κ P t) ρ₀ (aux_tr_trunc P t h, aux_tr_out P x₀ t h)

theorem aux_tr_C_meas (t : ℕ) : Measurable (aux_tr_C E P ρ₀ x₀ t) :=
  (aux_tr_cf_meas E _ _ ρ₀).comp ((aux_tr_trunc_meas P t).prodMk (aux_tr_out_meas P x₀ t))

theorem aux_tr_C_trunc (t : ℕ) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) :
    aux_tr_C E P ρ₀ x₀ t h = aux_tr_C E P ρ₀ x₀ t (aux_tr_trunc P (t+1) h) := by
  unfold aux_tr_C
  rw [aux_tr_trunc_trunc P (Nat.le_succ t)]
  congr 2
  simp [aux_tr_out, aux_tr_trunc]

theorem aux_tr_C_upd_lt {t N : ℕ} (htN : t < N) (z : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) :
    aux_tr_C E P ρ₀ x₀ t (aux_tr_upd P N z) = aux_tr_C E P ρ₀ x₀ t z.1 := by
  rw [aux_tr_C_trunc, aux_tr_trunc_upd P htN, ← aux_tr_C_trunc]

theorem aux_tr_C_upd_eq (N : ℕ) (z : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome) :
    aux_tr_C E P ρ₀ x₀ N (aux_tr_upd P N z) =
      aux_tr_cf E (transcriptLaw P ρ₀ N) (aux_tr_κ P N) ρ₀ (aux_tr_trunc P N z.1, z.2) := by
  unfold aux_tr_C
  rw [aux_tr_trunc_upd P le_rfl]
  congr 2
  simp [aux_tr_out, aux_tr_upd]

def aux_tr_F (θ : Vec (gaussDim d)) (n : ℕ) (h : P.Seed × (ℕ → (Unit ⊕ P.Outcome))) : ℝ≥0∞ :=
  ∏ t ∈ Finset.range n, ENNReal.ofReal (1 + dot (aux_tr_C E P ρ₀ x₀ t h) θ)

theorem aux_tr_dot_meas {Z : Type*} [MeasurableSpace Z] (f : Z → Vec (gaussDim d)) (hf : Measurable f)
    (θ : Vec (gaussDim d)) : Measurable (fun z => ENNReal.ofReal (1 + dot (f z) θ)) := by
  refine ENNReal.measurable_ofReal.comp (measurable_const.add ?_)
  unfold dot
  exact Finset.measurable_sum _ (fun i _ => ((measurable_pi_apply i).comp hf).mul_const _)

theorem aux_tr_F_meas (θ : Vec (gaussDim d)) (n : ℕ) : Measurable (aux_tr_F E P ρ₀ x₀ θ n) :=
  Finset.measurable_prod _ (fun t _ => aux_tr_dot_meas _ (aux_tr_C_meas E P ρ₀ x₀ t) θ)

include hd hρ₀ in
theorem aux_tr_tilt (θ : Vec (gaussDim d))
    (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)) (n : ℕ) :
    transcriptLaw P ⟨encoded E θ, hρ⟩ n =
      (transcriptLaw P ρ₀ n).withDensity (aux_tr_F E P ρ₀ x₀ θ n) := by
  induction n with
  | zero =>
    have : aux_tr_F E P ρ₀ x₀ θ 0 = 1 := by funext h; simp [aux_tr_F]
    rw [this, withDensity_one]; rfl
  | succ n ih =>
    rw [aux_tr_G1 P _ n, ih, aux_tr_G4 _ _ _ (aux_tr_F_meas E P ρ₀ x₀ θ n),
      aux_tr_K9 hd E (transcriptLaw P ρ₀ n) (P.measurement n) (aux_tr_κ P n) (aux_tr_κ_born P n) ρ₀ hρ₀ θ hρ,
      ← withDensity_mul _ (aux_tr_dot_meas _ (aux_tr_cf_meas E _ _ ρ₀) θ)
        (show Measurable (fun z : (P.Seed × (ℕ → (Unit ⊕ P.Outcome))) × P.Outcome =>
          aux_tr_F E P ρ₀ x₀ θ n z.1) from (aux_tr_F_meas E P ρ₀ x₀ θ n).comp measurable_fst),
      aux_tr_G1 P ρ₀ n, ← aux_tr_G5 _ _ (aux_tr_upd_meas P n) _ (aux_tr_F_meas E P ρ₀ x₀ θ (n+1))]
    congr 1
    refine withDensity_congr_ae ?_
    filter_upwards [aux_tr_aeFst _ (aux_tr_κ P n ρ₀) (aux_tr_G2 P ρ₀ n)] with z hz
    have hz' := aux_tr_Z_trunc P n z.1 hz
    simp only [Pi.mul_apply, aux_tr_F, Finset.prod_range_succ]
    rw [mul_comm]
    congr 1
    · refine Finset.prod_congr rfl (fun t ht => ?_)
      rw [aux_tr_C_upd_lt E P ρ₀ x₀ (Finset.mem_range.mp ht)]
    · rw [aux_tr_C_upd_eq, hz']

include hd hρ₀ in
theorem aux_tr_mart (N t : ℕ) (htN : t < N) (g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ)
    (hg : Measurable g) (hb : ∀ h, |g h| ≤ 1) (hgt : ∀ h, g h = g (aux_tr_trunc P t h))
    (i : Fin (gaussDim d)) :
    ∫ h, g h * aux_tr_C E P ρ₀ x₀ t h i ∂(transcriptLaw P ρ₀ N) = 0 := by
  set φ := fun h => g h * aux_tr_C E P ρ₀ x₀ t h i with hφdef
  have hφm : Measurable φ := hg.mul ((measurable_pi_apply i).comp (aux_tr_C_meas E P ρ₀ x₀ t))
  have hφ : ∀ h, φ h = φ (aux_tr_trunc P (t+1) h) := by
    intro h
    simp only [hφdef]
    rw [← aux_tr_C_trunc, hgt h, hgt (aux_tr_trunc P (t+1) h), aux_tr_trunc_trunc P (Nat.le_succ t)]
  show ∫ h, φ h ∂(transcriptLaw P ρ₀ N) = 0
  rw [integral_congr_ae (Filter.Eventually.of_forall hφ),
    ← integral_map (aux_tr_trunc_meas P (t+1)).aemeasurable hφm.aestronglyMeasurable,
    aux_tr_G3 P ρ₀ (t+1) N htN, aux_tr_G1 P ρ₀ t,
    integral_map (aux_tr_upd_meas P t).aemeasurable hφm.aestronglyMeasurable]
  rw [← aux_tr_K10 hd E (transcriptLaw P ρ₀ t) (P.measurement t) (aux_tr_κ P t) (aux_tr_κ_born P t) ρ₀ hρ₀
    g hg hb i]
  refine integral_congr_ae ?_
  filter_upwards [aux_tr_aeFst _ (aux_tr_κ P t ρ₀) (aux_tr_G2 P ρ₀ t)] with z hz
  have hz' := aux_tr_Z_trunc P t z.1 hz
  simp only [hφdef]
  rw [hgt, aux_tr_trunc_upd P le_rfl, ← hgt, aux_tr_C_upd_eq, hz']

end assembly

theorem solution {d : ℕ} (hd : 0 < d) (E : Encoding d) (P : Protocol d) (N : ℕ)
    (ρ₀ : State d) (hρ₀ : ρ₀.val = (1 / (d : ℝ)) • (1 : Op d)) :
  ∃ c : ℕ → P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → Vec (gaussDim d),
    (∀ t, Measurable (c t)) ∧
    (∀ t h, c t h = c t (h.1, fun i => if i < t + 1 then h.2 i else Sum.inl ())) ∧
    (∀ t h, ((1 : Op d) + perturbation E (c t h)).PosSemidef) ∧
    (∀ t, t < N → ∀ g : P.Seed × (ℕ → (Unit ⊕ P.Outcome)) → ℝ, Measurable g →
      (∀ h, |g h| ≤ 1) → (∀ h, g h = g (h.1, fun i => if i < t then h.2 i else Sum.inl ())) →
      ∀ i, ∫ h, g h * c t h i ∂(transcriptLaw P ρ₀ N) = 0) ∧
    (∀ θ (hρ : ProjectiveMeasurementEquilibration.IsDensityMatrix (encoded E θ)),
      transcriptLaw P ⟨encoded E θ, hρ⟩ N =
        (transcriptLaw P ρ₀ N).withDensity
          (fun h => ∏ t ∈ Finset.range N, ENNReal.ofReal (1 + dot (c t h) θ))) := by
  have hO : Nonempty P.Outcome := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 := (inferInstance : IsProbabilityMeasure
      (transcriptLaw P ρ₀ 0 ⊗ₘ aux_tr_κ P 0 ρ₀)).measure_univ
    rw [Set.univ_eq_empty_iff.mpr inferInstance] at h1
    simp at h1
  obtain ⟨x₀⟩ := hO
  refine ⟨aux_tr_C E P ρ₀ x₀, aux_tr_C_meas E P ρ₀ x₀, aux_tr_C_trunc E P ρ₀ x₀,
    fun t h => aux_tr_cf_psd E _ _ ρ₀ _, ?_, ?_⟩
  · intro t ht g hg hb hgt i
    exact aux_tr_mart hd E P ρ₀ hρ₀ x₀ N t ht g hg hb hgt i
  · intro θ hρ
    exact aux_tr_tilt hd E P ρ₀ hρ₀ x₀ θ hρ N
