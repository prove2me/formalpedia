-- Prove2me | solution 1 for TolProdTest.eq_56
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:25:06.419689+00:00
-- url     : https://prove2.me/submissions/02ef4a8c-1705-4b09-8c04-88c4f5a2f14b

import Mathlib
import Definitions.hex_d1.hex_f0.Def_TolProdTest_hk
import Definitions.hex_96.hex_91.Def_OptimalSpectrum_Entangled_uniformSphere

set_option autoImplicit false

open Matrix MeasureTheory
open scoped ComplexOrder

namespace E56

/-- radial Gamma integral -/
lemma radial (m : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * m + 1) * Real.exp (-r ^ 2) = (m.factorial : ℝ) / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * m + 1 : ℝ)) (by norm_num)
    (by have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have e : ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * m + 1) * Real.exp (-r ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e]
  push_cast
  rw [h]
  have : (2 * (m : ℝ) + 1 + 1) / 2 = (m : ℝ) + 1 := by ring
  rw [this, Real.Gamma_nat_eq_factorial]
  ring

/-- the one-dimensional complex Gaussian moment -/
lemma cgauss (m : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * m) * Real.exp (-‖z‖ ^ 2) = Real.pi * (m.factorial : ℝ) := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have e : ∀ p ∈ polarCoord.target, p.1 • (‖Complex.polarCoord.symm p‖ ^ (2 * m) *
      Real.exp (-‖Complex.polarCoord.symm p‖ ^ 2)) = p.1 ^ (2 * m + 1) * Real.exp (-p.1 ^ 2) * 1 := by
    intro p hp
    rw [Complex.norm_polarCoord_symm, abs_of_pos (by rw [polarCoord_target] at hp; exact hp.1),
      smul_eq_mul]
    ring
  rw [setIntegral_congr_fun (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo) e,
    polarCoord_target, Measure.volume_eq_prod]
  have h3 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun r : ℝ => r ^ (2 * m + 1) * Real.exp (-r ^ 2)) (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0)
    (Set.Ioo (-Real.pi) Real.pi)
  beta_reduce at h3
  rw [h3, radial]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
    Real.volume_real_Ioo, smul_eq_mul, mul_one]
  rw [max_eq_left (by linarith [Real.pi_pos])]
  ring

variable {D : ℕ}

/-- the monomial `∏ |x_j|^{2 n_j}` -/
noncomputable def Fn (n : Fin D → ℕ) (x : EuclideanSpace ℂ (Fin D)) : ℝ := ∏ j, ‖x j‖ ^ (2 * n j)

lemma gauss_prod (n : Fin D → ℕ) :
    ∫ y : Fin D → ℂ, ∏ j, (‖y j‖ ^ (2 * n j) * Real.exp (-‖y j‖ ^ 2)) =
      ∏ j, (Real.pi * ((n j).factorial : ℝ)) := by
  rw [volume_pi]
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : Fin D => (volume : Measure ℂ))
    (fun j (z : ℂ) => ‖z‖ ^ (2 * n j) * Real.exp (-‖z‖ ^ 2))
  beta_reduce at h
  rw [h]
  exact Finset.prod_congr rfl (fun j _ => cgauss (n j))

/-- the Haar constant comparing `EuclideanSpace ℂ (Fin D)` with `Fin D → ℂ` -/
noncomputable def cH (D : ℕ) : ℝ :=
  (Measure.addHaarScalarFactor ((volume : Measure (EuclideanSpace ℂ (Fin D))).map
    (EuclideanSpace.equiv (Fin D) ℂ)) (volume : Measure (Fin D → ℂ)) : ℝ)

lemma cH_pos : 0 < cH D := by
  unfold cH
  exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

lemma gauss_E (n : Fin D → ℕ) :
    ∫ x : EuclideanSpace ℂ (Fin D), Fn n x * Real.exp (-‖x‖ ^ 2) =
      cH D * ∏ j, (Real.pi * ((n j).factorial : ℝ)) := by
  set L := EuclideanSpace.equiv (Fin D) ℂ with hL
  set eM : EuclideanSpace ℂ (Fin D) ≃ᵐ (Fin D → ℂ) := L.toHomeomorph.toMeasurableEquiv with heM
  have hmap : (volume : Measure (EuclideanSpace ℂ (Fin D))).map eM =
      Measure.addHaarScalarFactor ((volume : Measure (EuclideanSpace ℂ (Fin D))).map L)
        (volume : Measure (Fin D → ℂ)) • (volume : Measure (Fin D → ℂ)) := by
    have : (volume : Measure (EuclideanSpace ℂ (Fin D))).map eM =
        (volume : Measure (EuclideanSpace ℂ (Fin D))).map L := rfl
    rw [this]
    exact Measure.isAddLeftInvariant_eq_smul _ _
  have h1 : ∫ x : EuclideanSpace ℂ (Fin D), Fn n x * Real.exp (-‖x‖ ^ 2) =
      ∫ y : Fin D → ℂ, Fn n (eM.symm y) * Real.exp (-‖eM.symm y‖ ^ 2)
        ∂((volume : Measure (EuclideanSpace ℂ (Fin D))).map eM) := by
    rw [MeasureTheory.integral_map_equiv]
    simp
  rw [h1, hmap, integral_smul_nnreal_measure]
  have h2 : ∀ y : Fin D → ℂ, Fn n (eM.symm y) * Real.exp (-‖eM.symm y‖ ^ 2) =
      ∏ j, (‖y j‖ ^ (2 * n j) * Real.exp (-‖y j‖ ^ 2)) := by
    intro y
    have hy : ∀ j, (eM.symm y) j = y j := fun j => rfl
    rw [EuclideanSpace.norm_sq_eq, Finset.prod_mul_distrib]
    unfold Fn
    simp only [hy]
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  simp only [h2]
  rw [gauss_prod]
  rfl

lemma finrank_E (D : ℕ) : Module.finrank ℝ (EuclideanSpace ℂ (Fin D)) = 2 * D := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin D)), Complex.finrank_real_complex,
    finrank_euclideanSpace, Fintype.card_fin]

lemma Fn_smul (n : Fin D → ℕ) (r : ℝ) (hr : 0 ≤ r) (u : EuclideanSpace ℂ (Fin D)) :
    Fn n (r • u) = r ^ (2 * ∑ j, n j) * Fn n u := by
  unfold Fn
  have : ∀ j, ‖(r • u) j‖ ^ (2 * n j) = r ^ (2 * n j) * ‖u j‖ ^ (2 * n j) := by
    intro j
    rw [PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow]
  simp only [this, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

lemma ioiPow_integral (m : ℕ) (h : ℝ → ℝ) :
    ∫ r : Set.Ioi (0 : ℝ), h r.1 ∂(Measure.volumeIoiPow m) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ m * h r := by
  unfold Measure.volumeIoiPow
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)]
  · rw [← integral_subtype_comap measurableSet_Ioi (fun r => r ^ m * h r)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun r => ?_))
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) m)]
  · exact Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)

/-- polar decomposition of the Gaussian moment -/
lemma polar (hD : 1 ≤ D) (n : Fin D → ℕ) :
    ∫ x : EuclideanSpace ℂ (Fin D), Fn n x * Real.exp (-‖x‖ ^ 2) =
      (∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin D)) 1, Fn n u.1
        ∂(volume : Measure (EuclideanSpace ℂ (Fin D))).toSphere) *
        (((∑ j, n j + D - 1).factorial : ℝ) / 2) := by
  haveI : Nontrivial (EuclideanSpace ℂ (Fin D)) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℂ (Fin D)) := by rw [finrank_E]; omega
    exact Module.nontrivial_of_finrank_pos this
  set g : EuclideanSpace ℂ (Fin D) → ℝ := fun x => Fn n x * Real.exp (-‖x‖ ^ 2) with hg
  have h1 : ∫ x : EuclideanSpace ℂ (Fin D), g x =
      ∫ x : ({0}ᶜ : Set (EuclideanSpace ℂ (Fin D))), g x
        ∂((volume : Measure (EuclideanSpace ℂ (Fin D))).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 := (Measure.measurePreserving_homeomorphUnitSphereProd
    (volume : Measure (EuclideanSpace ℂ (Fin D)))).symm
    (homeomorphUnitSphereProd (EuclideanSpace ℂ (Fin D))).toMeasurableEquiv
  have h3 : ∫ x : ({0}ᶜ : Set (EuclideanSpace ℂ (Fin D))), g x
        ∂((volume : Measure (EuclideanSpace ℂ (Fin D))).comap Subtype.val) =
      ∫ p : Metric.sphere (0 : EuclideanSpace ℂ (Fin D)) 1 × Set.Ioi (0 : ℝ),
        Fn n p.1.1 * (p.2.1 ^ (2 * ∑ j, n j) * Real.exp (-p.2.1 ^ 2))
        ∂((volume : Measure (EuclideanSpace ℂ (Fin D))).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℂ (Fin D)) - 1))) := by
    rw [← h2.integral_comp' (fun x => g x)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    simp only [hg, Homeomorph.toMeasurableEquiv_symm_coe, homeomorphUnitSphereProd_symm_apply_coe]
    have hr : 0 < p.2.1 := p.2.2
    have hu : ‖p.1.1‖ = 1 := by simp
    rw [Fn_smul n _ hr.le, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
    ring
  rw [h1, h3]
  have h4 := integral_prod_mul (μ := (volume : Measure (EuclideanSpace ℂ (Fin D))).toSphere)
    (ν := Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℂ (Fin D)) - 1))
    (fun u : Metric.sphere (0 : EuclideanSpace ℂ (Fin D)) 1 => Fn n u.1)
    (fun r : Set.Ioi (0 : ℝ) => r.1 ^ (2 * ∑ j, n j) * Real.exp (-r.1 ^ 2))
  beta_reduce at h4
  rw [h4]
  congr 1
  have h5 := ioiPow_integral (Module.finrank ℝ (EuclideanSpace ℂ (Fin D)) - 1)
    (fun r : ℝ => r ^ (2 * ∑ j, n j) * Real.exp (-r ^ 2))
  beta_reduce at h5
  rw [h5, finrank_E]
  have e : ∀ r : ℝ, r ^ (2 * D - 1) * (r ^ (2 * ∑ j, n j) * Real.exp (-r ^ 2)) =
      r ^ (2 * (∑ j, n j + D - 1) + 1) * Real.exp (-r ^ 2) := by
    intro r
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  simp only [e]
  exact radial _

lemma Fn_zero : Fn (fun _ : Fin D => 0) = fun _ => 1 := by
  funext x; simp [Fn]

lemma continuous_Fn (n : Fin D → ℕ) : Continuous (Fn n) := by
  unfold Fn; fun_prop

/-- the Dirichlet moments of the uniform measure on the complex sphere -/
lemma dirichlet (hD : 1 ≤ D) (n : Fin D → ℕ) :
    ∫ u, Fn n u ∂(OptimalSpectrum.Entangled.uniformSphere D) =
      (∏ j, ((n j).factorial : ℝ)) * ((D - 1).factorial : ℝ) / ((∑ j, n j + D - 1).factorial : ℝ) := by
  set σ := (volume : Measure (EuclideanSpace ℂ (Fin D))).toSphere with hσ
  set S : (Fin D → ℕ) → ℝ := fun n => ∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin D)) 1, Fn n u.1 ∂σ
    with hS
  have key : ∀ n : Fin D → ℕ, cH D * ∏ j, (Real.pi * ((n j).factorial : ℝ)) =
      S n * (((∑ j, n j + D - 1).factorial : ℝ) / 2) := by
    intro n; rw [← gauss_E, polar hD]
  have k0 := key (fun _ => 0)
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_const_zero, zero_add] at k0
  have hS0 : S (fun _ => 0) = σ.real Set.univ := by
    simp only [hS, Fn_zero, integral_const, smul_eq_mul, mul_one]
  have hpos : 0 < cH D * Real.pi ^ D := mul_pos cH_pos (pow_pos Real.pi_pos D)
  have hfac : (0 : ℝ) < ((D - 1).factorial : ℝ) / 2 := by positivity
  have hS0pos : 0 < S (fun _ => 0) := by
    by_contra h
    push_neg at h
    have : S (fun _ => 0) * (((D - 1).factorial : ℝ) / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h hfac.le
    linarith
  -- the integral against the normalized measure
  have hint : ∫ u, Fn n u ∂(OptimalSpectrum.Entangled.uniformSphere D) =
      S n / S (fun _ => 0) := by
    unfold OptimalSpectrum.Entangled.uniformSphere
    rw [integral_map (by fun_prop) (continuous_Fn n).aestronglyMeasurable, integral_smul_measure,
      hS0, ENNReal.toReal_inv]
    simp only [hS, smul_eq_mul, measureReal_def]
    rw [inv_mul_eq_div]
  rw [hint]
  have kn := key n
  have hKpos : (0 : ℝ) < ((∑ j, n j + D - 1).factorial : ℝ) / 2 := by positivity
  have hprod : ∏ j, (Real.pi * ((n j).factorial : ℝ)) = Real.pi ^ D * ∏ j, ((n j).factorial : ℝ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hSn : S n = cH D * (Real.pi ^ D * ∏ j, ((n j).factorial : ℝ)) /
      (((∑ j, n j + D - 1).factorial : ℝ) / 2) := by
    rw [← hprod, kn]; field_simp
  have hS0' : S (fun _ => 0) = cH D * Real.pi ^ D / (((D - 1).factorial : ℝ) / 2) := by
    rw [k0]; field_simp
  rw [hSn, hS0']
  have hcH := cH_pos (D := D)
  have hpi := pow_pos Real.pi_pos D
  field_simp

end E56

namespace E56
open TolProdTest

variable {D : ℕ}

local notation "TP" => ShadowTomography.UpperBound.tensorPow

lemma tp_mul {X : Type} [Fintype X] (A B : Matrix X X ℂ) (k : ℕ) :
    TP (A * B) k = TP A k * TP B k := by
  ext x y
  simp only [ShadowTomography.UpperBound.tensorPow, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma tp_conj {X : Type} [Fintype X] (A : Matrix X X ℂ) (k : ℕ) : TP Aᴴ k = (TP A k)ᴴ := by
  ext x y
  simp [ShadowTomography.UpperBound.tensorPow, Matrix.conjTranspose_apply, star_prod]

lemma tp_one {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) : TP (1 : Matrix X X ℂ) k = 1 := by
  ext x y
  simp only [ShadowTomography.UpperBound.tensorPow, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    have : ∃ t, x t ≠ y t := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    obtain ⟨t, ht⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg ht])

lemma permOp_tp {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) (π : Equiv.Perm (Fin k))
    (U : Matrix X X ℂ) :
    OptimalSpectrum.Entangled.permOp π * TP U k = TP U k * OptimalSpectrum.Entangled.permOp π := by
  ext x y
  simp only [Matrix.mul_apply, OptimalSpectrum.Entangled.permOp, Matrix.of_apply,
    ShadowTomography.UpperBound.tensorPow]
  have h1 : ∀ z : Fin k → X, (x = z ∘ ⇑π.symm) ↔ (z = x ∘ ⇑π) := by
    intro z; constructor
    · intro h; subst h; funext t; simp
    · intro h; subst h; funext t; simp
  simp only [h1, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact Fintype.prod_equiv π _ _ (fun t => by simp)

lemma symProj_tp {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) (U : Matrix X X ℂ) :
    QMAPlusGap.symProj (ι := X) k * TP U k = TP U k * QMAPlusGap.symProj (ι := X) k := by
  unfold QMAPlusGap.symProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => permOp_tp k π U)

lemma hk_conj {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) (U Dm : Matrix X X ℂ)
    (hU : Uᴴ * U = 1) : hk k (U * Dm * Uᴴ) = hk k Dm := by
  unfold hk
  rw [tp_mul, tp_mul, tp_conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, symProj_tp,
    Matrix.mul_assoc (TP U k), Matrix.mul_assoc (TP U k), Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, ← tp_conj, ← tp_mul, hU, tp_one, Matrix.mul_one]

end E56

namespace E56
open TolProdTest

variable {D : ℕ}

/-- fibre counts of a word -/
def cnt {k : ℕ} (x : Fin k → Fin D) (j : Fin D) : ℕ := Fintype.card {t // x t = j}

lemma hk_diag (k : ℕ) (l : Fin D → ℂ) :
    hk k (Matrix.diagonal l) = ∑ x : Fin k → Fin D,
      ((Fintype.card {σ : Equiv.Perm (Fin k) // x ∘ σ = x} : ℂ) / (k.factorial : ℂ)) *
        ∏ t, l (x t) := by
  unfold hk QMAPlusGap.symProj
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply,
    OptimalSpectrum.Entangled.permOp, Matrix.of_apply, ShadowTomography.UpperBound.tensorPow,
    Matrix.diagonal_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hy : ∀ y : Fin k → Fin D, (∏ t, (if y t = x t then l (y t) else 0)) =
      if y = x then ∏ t, l (x t) else 0 := by
    intro y
    by_cases h : y = x
    · subst h; simp
    · rw [if_neg h]
      have : ∃ t, y t ≠ x t := by
        by_contra hc; push_neg at hc; exact h (funext hc)
      obtain ⟨t, ht⟩ := this
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [if_neg ht])
  simp only [hy, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [div_eq_inv_mul]
  congr 1
  rw [Finset.sum_boole, Fintype.card_subtype]
  congr 2
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;>
  · intro h
    funext t
    have h1 := congrFun h (σ t)
    have h2 := congrFun h (σ.symm t)
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1 h2 ⊢
    first | exact h1.symm | exact h1 | exact h2.symm | exact h2

lemma integrable_Fn (hD : 1 ≤ D) (n : Fin D → ℕ) :
    Integrable (Fn n) (OptimalSpectrum.Entangled.uniformSphere D) := by
  haveI : Nontrivial (EuclideanSpace ℂ (Fin D)) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℂ (Fin D)) := by rw [finrank_E]; omega
    exact Module.nontrivial_of_finrank_pos this
  unfold OptimalSpectrum.Entangled.uniformSphere
  rw [integrable_map_measure (continuous_Fn n).aestronglyMeasurable (by fun_prop)]
  refine Integrable.smul_measure ?_ ?_
  swap
  · rw [ENNReal.inv_ne_top]
    exact Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hc : Continuous (Fn n ∘ (Subtype.val : Metric.sphere (0 : EuclideanSpace ℂ (Fin D)) 1 → _)) :=
    (continuous_Fn n).comp continuous_subtype_val
  rw [← integrableOn_univ]
  exact hc.continuousOn.integrableOn_compact isCompact_univ

lemma prod_fiber {k : ℕ} (x : Fin k → Fin D) (u : EuclideanSpace ℂ (Fin D)) :
    ∏ t, ‖u (x t)‖ ^ 2 = Fn (cnt x) u := by
  unfold Fn cnt
  rw [← Finset.prod_fiberwise Finset.univ x]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Finset.prod_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
    Finset.prod_const, Fintype.card_subtype, ← pow_mul, mul_comm]

lemma sum_cnt {k : ℕ} (x : Fin k → Fin D) : ∑ j, cnt x j = k := by
  unfold cnt
  simp only [Fintype.card_subtype]
  rw [← Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ (x t)), Finset.card_univ,
    Fintype.card_fin]

lemma rhs_diag (hD : 1 ≤ D) (k : ℕ) (l : Fin D → ℝ) :
    ∫ u, (star (fun i => u i) ⬝ᵥ (Matrix.diagonal (fun i => (l i : ℂ)) *ᵥ fun i => u i)) ^ k
      ∂(OptimalSpectrum.Entangled.uniformSphere D) =
      ((∑ x : Fin k → Fin D, (∏ j, ((cnt x j).factorial : ℝ)) * ((D - 1).factorial : ℝ) /
        ((k + D - 1).factorial : ℝ) * ∏ t, l (x t) : ℝ) : ℂ) := by
  have hpt : ∀ u : EuclideanSpace ℂ (Fin D),
      (star (fun i => u i) ⬝ᵥ (Matrix.diagonal (fun i => (l i : ℂ)) *ᵥ fun i => u i)) ^ k =
      ((∑ x : Fin k → Fin D, (∏ t, l (x t)) * Fn (cnt x) u : ℝ) : ℂ) := by
    intro u
    have h1 : star (fun i => u i) ⬝ᵥ (Matrix.diagonal (fun i => (l i : ℂ)) *ᵥ fun i => u i) =
        ((∑ j, l j * ‖u j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
      have : star (u j) * u j = ((‖u j‖ : ℝ) : ℂ) ^ 2 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [← this]; ring
    rw [h1, ← Complex.ofReal_pow]
    congr 1
    rw [← Fin.prod_const, Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.prod_mul_distrib, prod_fiber]
  simp only [hpt]
  rw [integral_complex_ofReal]
  congr 1
  rw [integral_finset_sum _ (fun x _ => (integrable_Fn hD (cnt x)).const_mul _)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [integral_const_mul, dirichlet hD, sum_cnt]
  ring

end E56

namespace E56
open TolProdTest

variable {D : ℕ}

/-- the isometry `u ↦ V u` of `ℂ^D` for a unitary matrix `V` -/
noncomputable def Wiso (V : Matrix (Fin D) (Fin D) ℂ) (h1 : V * Vᴴ = 1) (h2 : Vᴴ * V = 1) :
    EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin D) :=
  { toLinearEquiv :=
      (LinearEquiv.ofLinear
        ((EuclideanSpace.equiv (Fin D) ℂ).symm.toLinearMap ∘ₗ Matrix.mulVecLin V ∘ₗ
          (EuclideanSpace.equiv (Fin D) ℂ).toLinearMap)
        ((EuclideanSpace.equiv (Fin D) ℂ).symm.toLinearMap ∘ₗ Matrix.mulVecLin Vᴴ ∘ₗ
          (EuclideanSpace.equiv (Fin D) ℂ).toLinearMap)
        (by
          ext u i
          have he : ∀ v : Fin D → ℂ, EuclideanSpace.equiv (Fin D) ℂ (WithLp.toLp 2 v) = v :=
            fun v => rfl
          simp [he, Matrix.mulVec_mulVec, h1])
        (by
          ext u i
          have he : ∀ v : Fin D → ℂ, EuclideanSpace.equiv (Fin D) ℂ (WithLp.toLp 2 v) = v :=
            fun v => rfl
          simp [he, Matrix.mulVec_mulVec, h2])).restrictScalars ℝ
    norm_map' := by
      intro u
      show ‖(EuclideanSpace.equiv (Fin D) ℂ).symm (V *ᵥ EuclideanSpace.equiv (Fin D) ℂ u)‖ = ‖u‖
      have e : ∀ w : EuclideanSpace ℂ (Fin D), ‖w‖ ^ 2 =
          (star (EuclideanSpace.equiv (Fin D) ℂ w) ⬝ᵥ EuclideanSpace.equiv (Fin D) ℂ w).re := by
        intro w
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
        rfl
      have hsq : ‖(EuclideanSpace.equiv (Fin D) ℂ).symm
            (V *ᵥ EuclideanSpace.equiv (Fin D) ℂ u)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [e, e]
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h2,
          Matrix.one_mulVec]
      have h0 : 0 ≤ ‖(EuclideanSpace.equiv (Fin D) ℂ).symm
          (V *ᵥ EuclideanSpace.equiv (Fin D) ℂ u)‖ := norm_nonneg _
      exact (sq_eq_sq₀ h0 (norm_nonneg u)).1 hsq }

lemma Wiso_apply (V : Matrix (Fin D) (Fin D) ℂ) (h1 : V * Vᴴ = 1) (h2 : Vᴴ * V = 1)
    (u : EuclideanSpace ℂ (Fin D)) (i : Fin D) :
    (Wiso V h1 h2 u) i = (V *ᵥ (fun j => u j)) i := rfl

open scoped Pointwise

/-- an isometry restricted to the unit sphere -/
noncomputable def Wsph (W : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin D)) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin D)) 1 → Metric.sphere (0 : EuclideanSpace ℂ (Fin D)) 1 :=
  fun u => ⟨W u.1, by rw [mem_sphere_zero_iff_norm, W.norm_map]; exact norm_eq_of_mem_sphere u⟩

lemma continuous_Wsph (W : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin D)) :
    Continuous (Wsph W) :=
  (W.continuous.comp continuous_subtype_val).subtype_mk _

lemma toSphere_map (W : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin D)) :
    ((volume : Measure (EuclideanSpace ℂ (Fin D))).toSphere).map (Wsph W) =
      (volume : Measure (EuclideanSpace ℂ (Fin D))).toSphere := by
  ext s hs
  have hmeas : Measurable (Wsph W) := (continuous_Wsph W).measurable
  rw [Measure.map_apply hmeas hs, Measure.toSphere_apply' _ (hmeas hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • ((↑) '' (Wsph W ⁻¹' s) : Set (EuclideanSpace ℂ (Fin D))) =
      W ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul, Set.mem_image]
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, (Wsph W u).1, ⟨Wsph W u, hu, rfl⟩, by rw [map_smul]; rfl⟩
    · rintro ⟨r, hr, y, ⟨v, hv, rfl⟩, hWx⟩
      refine ⟨r, hr, (Wsph W.symm v).1, ⟨Wsph W.symm v, ?_, rfl⟩, ?_⟩
      · have : Wsph W (Wsph W.symm v) = v := by
          apply Subtype.ext; simp [Wsph]
        rw [this]; exact hv
      · have : x = W.symm (W x) := by simp
        rw [this, ← hWx, map_smul]
        rfl
  rw [hset]
  exact MeasurePreserving.measure_preimage_equiv (f := W.toHomeomorph.toMeasurableEquiv)
    W.measurePreserving _
  
end E56

namespace E56
open TolProdTest

variable {D : ℕ}

lemma uniformSphere_map (W : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin D)) :
    (OptimalSpectrum.Entangled.uniformSphere D).map W = OptimalSpectrum.Entangled.uniformSphere D := by
  unfold OptimalSpectrum.Entangled.uniformSphere
  rw [Measure.map_map W.continuous.measurable continuous_subtype_val.measurable]
  have hcomp : (W : EuclideanSpace ℂ (Fin D) → EuclideanSpace ℂ (Fin D)) ∘ Subtype.val =
      Subtype.val ∘ Wsph W := rfl
  rw [hcomp, ← Measure.map_map continuous_subtype_val.measurable (continuous_Wsph W).measurable,
    Measure.map_smul, toSphere_map]

lemma integral_inv (W : EuclideanSpace ℂ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin D))
    (F : EuclideanSpace ℂ (Fin D) → ℂ) :
    ∫ u, F (W u) ∂(OptimalSpectrum.Entangled.uniformSphere D) =
      ∫ u, F u ∂(OptimalSpectrum.Entangled.uniformSphere D) := by
  conv_rhs => rw [← uniformSphere_map W]
  rw [show ((OptimalSpectrum.Entangled.uniformSphere D).map W) =
      (OptimalSpectrum.Entangled.uniformSphere D).map W.toHomeomorph.toMeasurableEquiv from rfl,
    MeasureTheory.integral_map_equiv]
  rfl

end E56

open TolProdTest in
theorem solution (D k : ℕ) (hD : 1 ≤ D) (hk1 : 1 ≤ k) (A : Matrix (Fin D) (Fin D) ℂ) (hA : A.PosSemidef) :
    hk k A = ((Nat.choose (k + D - 1) k : ℕ) : ℂ) *
      ∫ u, (star (fun i => u i) ⬝ᵥ (A *ᵥ fun i => u i)) ^ k ∂(OptimalSpectrum.Entangled.uniformSphere D) := by
  set U : Matrix (Fin D) (Fin D) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) with hUdef
  set l := hA.1.eigenvalues with hl
  have hU1 : U * Uᴴ = 1 := by
    rw [hUdef, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2
  have hU2 : Uᴴ * U = 1 := by
    rw [hUdef, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i => ((l i : ℝ) : ℂ)) * Uᴴ := by
    have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [h, hUdef, Matrix.star_eq_conjTranspose]
    rfl
  -- left-hand side
  have hL : hk k A = hk k (Matrix.diagonal (fun i => ((l i : ℝ) : ℂ))) := by
    rw [hspec]; exact E56.hk_conj k U _ hU2
  -- right-hand side
  set V := Uᴴ with hV
  have hV1 : V * Vᴴ = 1 := by rw [hV, Matrix.conjTranspose_conjTranspose]; exact hU2
  have hV2 : Vᴴ * V = 1 := by rw [hV, Matrix.conjTranspose_conjTranspose]; exact hU1
  have hpt : ∀ u : EuclideanSpace ℂ (Fin D),
      (star (fun i => u i) ⬝ᵥ (A *ᵥ fun i => u i)) ^ k =
      (fun w : EuclideanSpace ℂ (Fin D) =>
        (star (fun i => w i) ⬝ᵥ (Matrix.diagonal (fun i => ((l i : ℝ) : ℂ)) *ᵥ fun i => w i)) ^ k)
        (E56.Wiso V hV1 hV2 u) := by
    intro u
    simp only
    have hw : (fun i => (E56.Wiso V hV1 hV2 u) i) = V *ᵥ (fun i => u i) := rfl
    rw [hw]
    congr 1
    have e : A = Vᴴ * Matrix.diagonal (fun i => ((l i : ℝ) : ℂ)) * V := by
      rw [hV, Matrix.conjTranspose_conjTranspose]; exact hspec
    rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.star_mulVec]
  simp only [hpt]
  rw [E56.integral_inv (E56.Wiso V hV1 hV2)
    (fun w : EuclideanSpace ℂ (Fin D) =>
      (star (fun i => w i) ⬝ᵥ (Matrix.diagonal (fun i => ((l i : ℝ) : ℂ)) *ᵥ fun i => w i)) ^ k)]
  rw [E56.rhs_diag hD k l, hL, E56.hk_diag]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [DomMulAct.stabilizer_card x]
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + D - 1 by omega)
  rw [show k + D - 1 - k = D - 1 by omega] at hc
  have hc' : ((Nat.choose (k + D - 1) k : ℂ) * (k.factorial : ℂ) * ((D - 1).factorial : ℂ)) =
      ((k + D - 1).factorial : ℂ) := by exact_mod_cast hc
  have hk0 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hK0 : ((k + D - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hC0 : ((Nat.choose (k + D - 1) k : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  unfold E56.cnt
  push_cast
  rw [← hc']
  field_simp
