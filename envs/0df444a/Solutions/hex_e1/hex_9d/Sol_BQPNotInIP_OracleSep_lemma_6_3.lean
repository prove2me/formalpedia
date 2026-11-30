-- Prove2me | solution 1 for BQPNotInIP.OracleSep.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:31:28.812071+00:00
-- url     : https://prove2.me/submissions/f613d598-7425-4e19-b3b4-f11604e8b2fc

import Theorems.hex_10.hex_67.Thm_BQPNotInIP_OracleSep_claim_6_3_1
import Theorems.hex_e7.hex_90.Thm_FBMStrongSim_RecordBreak_lemma_3_3
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false
namespace R63L
open BQPNotInIP.OracleSep
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1
lemma rot_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (ρ : Measure E) [IsGaussian ρ] (h0 : ρ[id] = 0) (c δ : ℝ) (hc : c ^ 2 + δ ^ 2 = 1)
    (hδ : 0 ≤ δ) :
    (ρ.prod ρ).map (fun p : E × E => c • p.1 + δ • p.2) = ρ := by
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg δ, sq_nonneg (c+1), sq_nonneg (c-1)]
  set θ := Real.arccos c
  have hcos : Real.cos θ = c := Real.cos_arccos hc1.1 hc1.2
  have hsin : Real.sin θ = δ := by
    rw [Real.sin_arccos]
    have : δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ).symm
    rw [this]; congr 1; linarith
  have hrot := IsGaussian.map_rotation_eq_self h0 θ
  have : (fun p : E × E => c • p.1 + δ • p.2) = Prod.fst ∘ (ContinuousLinearMap.rotation θ) := by
    funext p; simp [ContinuousLinearMap.rotation_apply, hcos, hsin]
  rw [this, ← Measure.map_map measurable_fst (ContinuousLinearMap.rotation θ).continuous.measurable,
    hrot]
  simp
lemma toFun_eq (m : ℕ) : (fun x : EuclideanSpace ℝ (Fin m) => fun i => x i) =
    ⇑(EuclideanSpace.equiv (Fin m) ℝ) := by
  funext x i; rfl
lemma marginal (m : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosSemidef) (i : Fin m) :
    (gaussian m S).map (fun d => d i) = gaussianReal 0 (S i i).toNNReal := by
  unfold gaussian
  rw [Measure.map_map (measurable_pi_apply i) (by rw [toFun_eq]; exact (EuclideanSpace.equiv (Fin m) ℝ).continuous.measurable)]
  have := (measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin m))) hS (i := i)).map_eq
  simp only [Function.comp_def]; simpa using this
instance isGaussian_gaussian (m : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) : IsGaussian (gaussian m S) := by
  unfold gaussian; rw [toFun_eq]; infer_instance
lemma gaussian_center (m : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) : (gaussian m S)[id] = 0 := by
  unfold gaussian
  rw [toFun_eq, integral_map (EuclideanSpace.equiv (Fin m) ℝ).continuous.measurable.aemeasurable
    (by fun_prop)]
  simp only [id_eq]
  rw [ContinuousLinearEquiv.integral_comp_comm]
  simp
lemma gaussian_one_eq_pi (m : ℕ) : gaussian m 1 = Measure.pi (fun _ : Fin m => γ) := by
  unfold gaussian
  rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have : ((fun x : EuclideanSpace ℝ (Fin m) => fun i => x i) ∘ WithLp.toLp 2) = id := by
    funext x; rfl
  rw [this, Measure.map_id]
lemma pair_center (m : ℕ) (cov : Matrix (Fin m) (Fin m) ℝ) : (gaussianPair 1 cov)[id] = 0 := by
  unfold gaussianPair
  have hi : Integrable (id : RVec m × RVec m → RVec m × RVec m) ((gaussian m 1).prod (gaussian m cov)) :=
    IsGaussian.integrable_id
  ext1
  · rw [show (∫ x, id x ∂((gaussian m 1).prod (gaussian m cov))).1 =
        (ContinuousLinearMap.fst ℝ (RVec m) (RVec m)) (∫ x, id x ∂((gaussian m 1).prod (gaussian m cov))) from rfl,
      ← ContinuousLinearMap.integral_comp_comm _ hi]
    simp only [ContinuousLinearMap.coe_fst', id_eq, Prod.fst_zero]
    rw [integral_fun_fst (f := fun x : RVec m => x)]
    have := gaussian_center m 1
    simp only [id_eq] at this
    simp [this]
  · rw [show (∫ x, id x ∂((gaussian m 1).prod (gaussian m cov))).2 =
        (ContinuousLinearMap.snd ℝ (RVec m) (RVec m)) (∫ x, id x ∂((gaussian m 1).prod (gaussian m cov))) from rfl,
      ← ContinuousLinearMap.integral_comp_comm _ hi]
    simp only [ContinuousLinearMap.coe_snd', id_eq, Prod.snd_zero]
    rw [integral_fun_snd (f := fun x : RVec m => x)]
    have := gaussian_center m cov
    simp only [id_eq] at this
    simp [this]
end R63L
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false
namespace R63L
open BQPNotInIP.OracleSep
lemma measurable_sign : Measurable Real.sign := by
  have : Real.sign = fun x : ℝ => if x < 0 then -1 else if 0 < x then 1 else 0 := by
    funext x; rfl
  rw [this]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
lemma abs_sign_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
lemma measurable_smoothSign (a δ : ℝ) : Measurable (smoothSign a δ) := by
  unfold smoothSign
  exact ((cdf (gaussianReal 0 1)).mono.measurable.comp (by fun_prop)).const_mul 2 |>.sub_const 1
lemma smoothSign_abs_le (a δ t : ℝ) : |smoothSign a δ t| ≤ 1 := by
  unfold smoothSign
  have h1 := cdf_nonneg (gaussianReal 0 1) ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)
  have h2 := cdf_le_one (gaussianReal 0 1) ((a + Real.sqrt (1 - δ ^ 2) * t) / δ)
  rw [abs_le]; constructor <;> linarith
lemma piece (Ψs s B : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : Set ℝ) (hE : MeasurableSet E)
    (h : ℝ → ℝ) (hh : Integrable h μ)
    (hcl : |s - (∫ z in E, h z ∂μ) / μ.real E| ≤ B) :
    Ψs * (s * μ.real E - ∫ z in E, h z ∂μ) ≤ |Ψs| * μ.real E * B := by
  by_cases h0 : μ.real E = 0
  · have : μ E = 0 := (measureReal_eq_zero_iff).1 h0
    rw [h0, setIntegral_measure_zero _ this]; simp
  · have hpos : 0 < μ.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have : s * μ.real E - ∫ z in E, h z ∂μ = μ.real E * (s - (∫ z in E, h z ∂μ) / μ.real E) := by
      field_simp
    rw [this]
    have h3 := le_abs_self (Ψs * (μ.real E * (s - (∫ z in E, h z ∂μ) / μ.real E)))
    rw [abs_mul, abs_mul, abs_of_pos hpos] at h3
    have h4 : |Ψs| * (μ.real E * |s - (∫ z in E, h z ∂μ) / μ.real E|) ≤ |Ψs| * (μ.real E * B) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcl hpos.le) (abs_nonneg _)
    linarith
lemma one_d (Ψ : ℝ → ℝ) (a d τ δ : ℝ) (hτ : (1:ℝ)/2 ≤ τ ∧ τ ≤ 1)
    (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    ∫ z, Ψ (Real.sign (a + (Real.sqrt τ * z + Real.sqrt (1-τ) * d))) *
        (Real.sign (a + (Real.sqrt τ * z + Real.sqrt (1-τ) * d)) -
          smoothSign a δ (Real.sqrt τ * z + Real.sqrt (1-τ) * d)) ∂(gaussianReal 0 1)
      ≤ 3*δ*(1+|a|+|d|) *
        ∫ z, |Ψ (Real.sign (a + (Real.sqrt τ * z + Real.sqrt (1-τ) * d)))| ∂(gaussianReal 0 1) := by
  set μ := gaussianReal 0 1
  set B := 3*δ*(1+|a|+|d|)
  set u : ℝ → ℝ := fun z => a + (Real.sqrt τ * z + Real.sqrt (1-τ) * d) with hu
  set h : ℝ → ℝ := fun z => smoothSign a δ (Real.sqrt τ * z + Real.sqrt (1-τ) * d) with hh
  have hum : Measurable u := by fun_prop
  have hhm : Measurable h := (measurable_smoothSign a δ).comp (by fun_prop)
  have hhi : Integrable h μ :=
    Integrable.of_bound hhm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact smoothSign_abs_le _ _ _)
  let Es : ℝ → Set ℝ := fun s => {z | Real.sign (u z) = s}
  have hEm : ∀ s, MeasurableSet (Es s) := fun s =>
    (measurable_sign.comp hum) (measurableSet_singleton s)
  have hσ : 0 < Real.sqrt τ := Real.sqrt_pos.2 (by linarith)
  have hE0 : μ (Es 0) = 0 := by
    apply measure_mono_null (t := {-(a + Real.sqrt (1-τ) * d) / Real.sqrt τ})
    · intro z hz
      simp only [Es, mem_setOf_eq, Real.sign_eq_zero_iff, hu] at hz
      simp only [mem_singleton_iff]
      field_simp; linarith
    · haveI := nullSingletonClass_gaussianReal (μ := (0:ℝ)) (v := 1) one_ne_zero
      exact measure_singleton _
  have hcl : ∀ s, (s = 1 ∨ s = -1) → |s - (∫ z in Es s, h z ∂μ) / μ.real (Es s)| ≤ B := by
    intro s hs
    have := claim_6_3_1 a d s τ δ hs hτ hδ
    simpa only using this
  have hf : ∀ z, Ψ (Real.sign (u z)) * (Real.sign (u z) - h z) =
      (Es 1).indicator (fun z => Ψ 1 * (1 - h z)) z + (Es (-1)).indicator (fun z => Ψ (-1) * (-1 - h z)) z
        + (Es 0).indicator (fun z => Ψ 0 * (0 - h z)) z := by
    intro z
    rcases Real.sign_apply_eq (u z) with h1 | h1 | h1 <;>
      simp only [Es, indicator, mem_setOf_eq, h1] <;> norm_num
  have hg : ∀ z, |Ψ (Real.sign (u z))| =
      (Es 1).indicator (fun _ => |Ψ 1|) z + (Es (-1)).indicator (fun _ => |Ψ (-1)|) z
        + (Es 0).indicator (fun _ => |Ψ 0|) z := by
    intro z
    rcases Real.sign_apply_eq (u z) with h1 | h1 | h1 <;>
      simp only [Es, indicator, mem_setOf_eq, h1] <;> norm_num
  have hI : ∀ (c s : ℝ), Integrable (fun z => c * (s - h z)) μ := fun c s =>
    ((integrable_const s).sub hhi).const_mul c
  change ∫ z, Ψ (Real.sign (u z)) * (Real.sign (u z) - h z) ∂μ ≤
    B * ∫ z, |Ψ (Real.sign (u z))| ∂μ
  simp_rw [hf, hg]
  have i1 := (hI (Ψ 1) 1).indicator (hEm 1)
  have i2 := (hI (Ψ (-1)) (-1)).indicator (hEm (-1))
  have i3 := (hI (Ψ 0) 0).indicator (hEm 0)
  have j1 := (integrable_const (μ := μ) |Ψ 1|).indicator (hEm 1)
  have j2 := (integrable_const (μ := μ) |Ψ (-1)|).indicator (hEm (-1))
  have j3 := (integrable_const (μ := μ) |Ψ 0|).indicator (hEm 0)
  rw [integral_add (f := fun z => (Es 1).indicator (fun z => Ψ 1 * (1 - h z)) z +
      (Es (-1)).indicator (fun z => Ψ (-1) * (-1 - h z)) z) (i1.add i2) i3,
    integral_add i1 i2,
    integral_add (f := fun z => (Es 1).indicator (fun _ => |Ψ 1|) z +
      (Es (-1)).indicator (fun _ => |Ψ (-1)|) z) (j1.add j2) j3,
    integral_add j1 j2]
  simp only [integral_indicator (hEm _)]
  rw [setIntegral_measure_zero _ hE0, setIntegral_const, setIntegral_const, setIntegral_const]
  have e1 : ∫ z in Es 1, Ψ 1 * (1 - h z) ∂μ = Ψ 1 * (1 * μ.real (Es 1) - ∫ z in Es 1, h z ∂μ) := by
    rw [integral_const_mul, integral_sub (integrable_const _).integrableOn hhi.integrableOn,
      setIntegral_const]; simp
  have e2 : ∫ z in Es (-1), Ψ (-1) * (-1 - h z) ∂μ =
      Ψ (-1) * ((-1) * μ.real (Es (-1)) - ∫ z in Es (-1), h z ∂μ) := by
    rw [integral_const_mul, integral_sub (integrable_const _).integrableOn hhi.integrableOn,
      setIntegral_const]; simp
  rw [e1, e2]
  have p1 := piece (Ψ 1) 1 B μ (Es 1) (hEm 1) h hhi (hcl 1 (Or.inl rfl))
  have p2 := piece (Ψ (-1)) (-1) B μ (Es (-1)) (hEm (-1)) h hhi (hcl (-1) (Or.inr rfl))
  have hB : 0 ≤ B := by have := hδ.1; positivity
  have h0 : 0 ≤ μ.real (Es 0) := measureReal_nonneg
  simp only [smul_eq_mul]
  nlinarith [abs_nonneg (Ψ 0), mul_nonneg (mul_nonneg h0 (abs_nonneg (Ψ 0))) hB]
end R63L
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false
namespace R63L
open BQPNotInIP.OracleSep
lemma fderiv_decomp {m : ℕ} (F : RVec m → ℝ) (x v : RVec m) :
    fderiv ℝ F x v = ∑ i, coordDeriv F i x * v i := by
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : RVec m) := by
    ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl
lemma convex_ineq {m : ℕ} (F : RVec m → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : ConvexOn ℝ Set.univ F) (x y : RVec m) :
    F x - F y ≤ ∑ i, coordDeriv F i x * (x i - y i) := by
  have hd : DifferentiableAt ℝ F x := hF.differentiable (by simp) x
  set g : ℝ → ℝ := F ∘ AffineMap.lineMap x y with hg
  have hgc : ConvexOn ℝ Set.univ g := by
    have := hc.comp_affineMap (AffineMap.lineMap x y)
    simpa using this
  have hgd : HasDerivAt g (fderiv ℝ F x (y - x)) 0 := by
    have h1 : HasDerivAt (AffineMap.lineMap x y : ℝ → RVec m) (y - x) 0 :=
      AffineMap.hasDerivAt_lineMap
    have h2 : HasFDerivAt F (fderiv ℝ F x) (AffineMap.lineMap x y (0:ℝ)) := by
      simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have := hgc.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hgd
  rw [slope_def_field] at this
  simp only [hg, Function.comp_apply, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, div_one] at this
  have e : fderiv ℝ F x (x - y) = -fderiv ℝ F x (y - x) := by
    rw [← map_neg, neg_sub]
  have := fderiv_decomp F x (x - y)
  simp only [Pi.sub_apply] at this
  linarith
lemma signs_insertNth {n : ℕ} (i : Fin (n+1)) (a d : RVec (n+1)) (τ x : ℝ) (y : Fin n → ℝ) :
    signs (a + (Real.sqrt τ • (Fin.insertNth i x y : RVec (n+1)) + Real.sqrt (1-τ) • d)) =
      Fin.insertNth i (Real.sign (a i + (Real.sqrt τ * x + Real.sqrt (1-τ) * d i)))
        (fun j => Real.sign (a (i.succAbove j) + (Real.sqrt τ * y j + Real.sqrt (1-τ) * d (i.succAbove j)))) := by
  funext k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp [signs]
  · simp [signs]
lemma coord_ub {n : ℕ} (i : Fin (n+1)) (ψ : RVec (n+1) → ℝ) (hψ : Measurable ψ) (C : ℝ)
    (hC : ∀ x, |ψ x| ≤ C) (a d : RVec (n+1)) (τ δ : ℝ) (hτ : (1:ℝ)/2 ≤ τ ∧ τ ≤ 1)
    (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    ∫ z, ψ (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d))) *
        (Real.sign (a i + (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)) -
          smoothSign (a i) δ (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i))
        ∂(Measure.pi fun _ : Fin (n+1) => γ)
      ≤ 3*δ*(1+|a i|+|d i|) *
        ∫ z, |ψ (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d)))|
          ∂(Measure.pi fun _ : Fin (n+1) => γ) := by
  set f : RVec (n+1) → ℝ := fun z => ψ (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d))) *
        (Real.sign (a i + (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)) -
          smoothSign (a i) δ (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)) with hf
  set g : RVec (n+1) → ℝ := fun z => |ψ (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d)))| with hg
  have hsm : Measurable fun z : RVec (n+1) => signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d)) :=
    measurable_pi_lambda _ fun k => measurable_sign.comp (by fun_prop)
  have hfm : Measurable f := (hψ.comp hsm).mul
    ((measurable_sign.comp (by fun_prop)).sub ((measurable_smoothSign _ _).comp (by fun_prop)))
  have hgm : Measurable g := (hψ.comp hsm).abs
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hfb : ∀ z, ‖f z‖ ≤ C * 2 := by
    intro z; rw [Real.norm_eq_abs, hf]; simp only; rw [abs_mul]
    have h1 := abs_sign_le (a i + (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i))
    have h2 := smoothSign_abs_le (a i) δ (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)
    have h3 : |Real.sign (a i + (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)) -
          smoothSign (a i) δ (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    exact mul_le_mul (hC _) h3 (abs_nonneg _) hC0
  have hgb : ∀ z, ‖g z‖ ≤ C := by intro z; rw [Real.norm_eq_abs, hg]; simp only [abs_abs]; exact hC _
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => γ) i).symm
  rw [← he.integral_comp' f, ← he.integral_comp' g]
  have hfi : Integrable (fun p => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm p))
      (γ.prod (Measure.pi fun _ : Fin n => γ)) :=
    Integrable.of_bound (hfm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable (C*2)
      (ae_of_all _ fun p => hfb _)
  have hgi : Integrable (fun p => g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm p))
      (γ.prod (Measure.pi fun _ : Fin n => γ)) :=
    Integrable.of_bound (hgm.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable C
      (ae_of_all _ fun p => hgb _)
  rw [integral_prod_symm _ hfi, integral_prod_symm _ hgi, ← integral_const_mul]
  refine integral_mono hfi.integral_prod_right (hgi.integral_prod_right.const_mul _) ?_
  intro y
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, hf, hg,
    signs_insertNth, Fin.insertNth_apply_same]
  exact one_d (fun s => ψ (Fin.insertNth i s
      (fun j => Real.sign (a (i.succAbove j) + (Real.sqrt τ * y j + Real.sqrt (1-τ) * d (i.succAbove j))))))
    (a i) (d i) τ δ hτ hδ
end R63L
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false
namespace R63L
open BQPNotInIP.OracleSep
lemma emax (n : ℕ) (cov : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) :
    ∫ d, ‖d‖ ∂(gaussian (n+1) cov) ≤ 2 * Real.sqrt (2 * Real.log (2 * ((n+1 : ℕ) : ℝ))) := by
  have hn : 0 < n + 1 := Nat.succ_pos n
  have hmarg : ∀ i, (gaussian (n+1) cov).map (fun d => d i) = γ := by
    intro i; rw [marginal _ _ hcov, hdiag]; simp
  have key := FBMStrongSim.RecordBreak.lemma_3_3 (P := gaussian (n+1) cov) hn
    (fun i (d : RVec (n+1)) => d i)
    (fun i => ⟨by rw [hmarg i]; infer_instance⟩)
    (fun i => by
      have : ∫ x, x ∂((gaussian (n+1) cov).map (fun d => d i)) = 0 := by rw [hmarg i]; simp
      rwa [integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)] at this)
    zero_le_one
    (fun i => by
      have h1 : Var[id; (gaussian (n+1) cov).map (fun d => d i)] = 1 := by
        rw [hmarg i, variance_id_gaussianReal]; simp
      have h2 := variance_map (μ := gaussian (n+1) cov) (X := (id : ℝ → ℝ))
        (Y := fun d : RVec (n+1) => d i) measurable_id.aemeasurable (measurable_pi_apply i).aemeasurable
      rw [h2] at h1
      simp only [Function.id_comp] at h1
      rw [h1]; norm_num)
  have heq : (fun d : RVec (n+1) => Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      fun i => |d i|) = fun d => ‖d‖ := by
    funext d
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm d i
    · refine (pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_
      · exact (abs_nonneg (d ⟨0, hn⟩)).trans (Finset.le_sup' (fun i => |d i|) (Finset.mem_univ _))
      · rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun i => |d i|) (Finset.mem_univ i)
  rw [heq] at key
  simpa using key
lemma cube_compact (m : ℕ) : IsCompact (cube m) := by
  have : cube m = Set.univ.pi (fun _ : Fin m => Icc (-1:ℝ) 1) := by
    ext x; simp only [cube, mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const, mem_Icc, abs_le]
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
lemma cube_closed (m : ℕ) : IsClosed (cube m) := (cube_compact m).isClosed
lemma signs_mem (m : ℕ) (x : RVec m) : signs x ∈ cube m := fun i => abs_sign_le _
lemma smoothSigns_mem (m : ℕ) (a : RVec m) (δ : ℝ) (x : RVec m) : smoothSigns a δ x ∈ cube m :=
  fun i => smoothSign_abs_le _ _ _
lemma measurable_signs (m : ℕ) : Measurable (signs : RVec m → RVec m) :=
  measurable_pi_lambda _ fun k => measurable_sign.comp (measurable_pi_apply k)
lemma measurable_smoothSigns (m : ℕ) (a : RVec m) (δ : ℝ) :
    Measurable (smoothSigns a δ : RVec m → RVec m) :=
  measurable_pi_lambda _ fun k => (measurable_smoothSign _ _).comp (measurable_pi_apply k)
lemma measurable_interpolate (m : ℕ) (τ : ℝ) : Measurable (interpolate τ : RVec m × RVec m → RVec m) := by
  unfold interpolate; fun_prop
lemma upper {n : ℕ} (F : RVec (n+1) → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : ConvexOn ℝ Set.univ F)
    (L : ℝ) (hgrad : ∀ x ∈ cube (n+1), gradientL1 F x ≤ L)
    (cov : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (a : RVec (n+1)) (τ δ : ℝ)
    (hτ : (1:ℝ)/2 ≤ τ ∧ τ ≤ 1) (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    (∫ z, F (signs (a + interpolate τ z)) ∂(gaussianPair 1 cov)) -
      (∫ z, F (smoothSigns a δ (interpolate τ z)) ∂(gaussianPair 1 cov))
      ≤ 3 * L * δ * (1 + ‖a‖ + 2 * Real.sqrt (2 * Real.log (2 * ((n+1 : ℕ) : ℝ)))) := by
  classical
  set P := gaussianPair 1 cov with hP
  haveI : IsProbabilityMeasure P := by rw [hP]; unfold gaussianPair; infer_instance
  have hFc : Continuous F := hF.continuous
  obtain ⟨CF, hCF⟩ := (cube_compact (n+1)).exists_bound_of_continuousOn hFc.continuousOn
  have hL0 : 0 ≤ L := by
    have := hgrad 0 (fun i => by simp)
    exact le_trans (Finset.sum_nonneg fun i _ => abs_nonneg _) this
  have hcd : ∀ i, Continuous (coordDeriv F i) := fun i =>
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  let ψ : Fin (n+1) → RVec (n+1) → ℝ := fun i x => if x ∈ cube (n+1) then coordDeriv F i x else 0
  have hψm : ∀ i, Measurable (ψ i) := fun i =>
    Measurable.ite (cube_closed (n+1)).measurableSet (hcd i).measurable measurable_const
  have hψb : ∀ i x, |ψ i x| ≤ L := by
    intro i x; simp only [ψ]; split_ifs with hx
    · exact le_trans (Finset.single_le_sum (f := fun j => |coordDeriv F j x|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (hgrad x hx)
    · simp [hL0]
  have hψsum : ∀ x ∈ cube (n+1), ∑ i, |ψ i x| ≤ L := by
    intro x hx; simp only [ψ, if_pos hx]; exact hgrad x hx
  have hSm : Measurable fun z : RVec (n+1) × RVec (n+1) => signs (a + interpolate τ z) :=
    (measurable_signs (n+1)).comp ((measurable_interpolate (n+1) τ).const_add a)
  have hHm : Measurable fun z : RVec (n+1) × RVec (n+1) => smoothSigns a δ (interpolate τ z) :=
    (measurable_smoothSigns (n+1) a δ).comp (measurable_interpolate (n+1) τ)
  have hI1 : Integrable (fun z => F (signs (a + interpolate τ z))) P :=
    Integrable.of_bound (hFc.measurable.comp hSm).aestronglyMeasurable CF
      (ae_of_all _ fun z => hCF _ (signs_mem _ _))
  have hI2 : Integrable (fun z => F (smoothSigns a δ (interpolate τ z))) P :=
    Integrable.of_bound (hFc.measurable.comp hHm).aestronglyMeasurable CF
      (ae_of_all _ fun z => hCF _ (smoothSigns_mem _ _ _ _))
  let T : RVec (n+1) × RVec (n+1) → ℝ := fun w => ∑ i, ψ i (signs (a + (Real.sqrt τ • w.1 + Real.sqrt (1-τ) • w.2))) *
      (Real.sign (a i + (Real.sqrt τ * w.1 i + Real.sqrt (1-τ) * w.2 i)) -
        smoothSign (a i) δ (Real.sqrt τ * w.1 i + Real.sqrt (1-τ) * w.2 i))
  have hTm : Measurable T := by
    refine Finset.measurable_sum _ fun i _ => ?_
    refine ((hψm i).comp ?_).mul ((measurable_sign.comp (by fun_prop)).sub
      ((measurable_smoothSign _ _).comp (by fun_prop)))
    exact (measurable_signs (n+1)).comp (by fun_prop)
  have hTb : ∀ w, ‖T w‖ ≤ ∑ _i : Fin (n+1), L * 2 := by
    intro w; rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    have h1 := abs_sign_le (a i + (Real.sqrt τ * w.1 i + Real.sqrt (1-τ) * w.2 i))
    have h2 := smoothSign_abs_le (a i) δ (Real.sqrt τ * w.1 i + Real.sqrt (1-τ) * w.2 i)
    exact mul_le_mul (hψb _ _) ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hL0
  have hTi : Integrable T P := Integrable.of_bound hTm.aestronglyMeasurable _ (ae_of_all _ hTb)
  have hpt : ∀ w, F (signs (a + interpolate τ w)) - F (smoothSigns a δ (interpolate τ w)) ≤ T w := by
    intro w
    have h := convex_ineq F hF hc (signs (a + interpolate τ w)) (smoothSigns a δ (interpolate τ w))
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    simp only [ψ]
    rw [if_pos (signs_mem _ _)]
    rfl
  rw [← integral_sub hI1 hI2]
  refine (integral_mono (hI1.sub hI2) hTi hpt).trans ?_
  have hP' : P = (gaussian (n+1) 1).prod (gaussian (n+1) cov) := rfl
  rw [hP', integral_prod_symm _ (by rw [← hP']; exact hTi)]
  set Mf : RVec (n+1) → ℝ := fun d => 3 * δ * (1 + ‖a‖ + ‖d‖) * L with hMf
  have hinner : ∀ d : RVec (n+1), ∫ z, T (z, d) ∂(gaussian (n+1) 1) ≤ Mf d := by
    intro d
    rw [gaussian_one_eq_pi]
    have hTi' : ∀ i, Integrable (fun z : RVec (n+1) => ψ i (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d))) *
      (Real.sign (a i + (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)) -
        smoothSign (a i) δ (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i))) (Measure.pi fun _ : Fin (n+1) => γ) := by
      intro i
      refine Integrable.of_bound (((hψm i).comp ((measurable_signs (n+1)).comp (by fun_prop))).mul
        ((measurable_sign.comp (by fun_prop)).sub ((measurable_smoothSign _ _).comp (by fun_prop)))).aestronglyMeasurable
        (L * 2) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_sign_le (a i + (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i))
      have h2 := smoothSign_abs_le (a i) δ (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)
      exact mul_le_mul (hψb _ _) ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hL0
    have hAi : ∀ i, Integrable (fun z : RVec (n+1) => |ψ i (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d)))|)
        (Measure.pi fun _ : Fin (n+1) => γ) := fun i =>
      Integrable.of_bound (((hψm i).comp ((measurable_signs (n+1)).comp (by fun_prop))).abs).aestronglyMeasurable
        L (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hψb _ _)
    change ∫ z, ∑ i, _ ∂(Measure.pi fun _ : Fin (n+1) => γ) ≤ _
    rw [integral_finset_sum _ fun i _ => hTi' i]
    have hstep : ∀ i ∈ Finset.univ, ∫ z, ψ i (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d))) *
      (Real.sign (a i + (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)) -
        smoothSign (a i) δ (Real.sqrt τ * z i + Real.sqrt (1-τ) * d i)) ∂(Measure.pi fun _ : Fin (n+1) => γ) ≤
        3 * δ * (1 + ‖a‖ + ‖d‖) * ∫ z, |ψ i (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d)))|
          ∂(Measure.pi fun _ : Fin (n+1) => γ) := by
      intro i _
      refine (coord_ub i (ψ i) (hψm i) L (hψb i) a d τ δ hτ hδ).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)
      have ha := norm_le_pi_norm a i
      have hd := norm_le_pi_norm d i
      rw [Real.norm_eq_abs] at ha hd
      have := hδ.1
      nlinarith
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum, ← integral_finset_sum _ fun i _ => hAi i, hMf]
    simp only
    rw [mul_comm _ L, ← mul_assoc]
    have hB : 0 ≤ 3 * δ * (1 + ‖a‖ + ‖d‖) := by have := hδ.1; positivity
    have : ∫ z, ∑ i, |ψ i (signs (a + (Real.sqrt τ • z + Real.sqrt (1-τ) • d)))|
        ∂(Measure.pi fun _ : Fin (n+1) => γ) ≤ L := by
      have := integral_mono (μ := Measure.pi fun _ : Fin (n+1) => γ)
        (integrable_finset_sum _ fun i _ => hAi i) (integrable_const L)
        (fun z => hψsum _ (signs_mem _ _))
      simpa using this
    nlinarith
  have hMi : Integrable Mf (gaussian (n+1) cov) := by
    simp only [hMf]
    exact (((integrable_const _).add (IsGaussian.integrable_id.norm)).const_mul _).mul_const _
  refine (integral_mono hTi.integral_prod_right hMi hinner).trans ?_
  have he := emax n cov hcov hdiag
  simp only [hMf]
  have hnorm : Integrable (fun d : RVec (n+1) => ‖d‖) (gaussian (n+1) cov) := IsGaussian.integrable_id.norm
  rw [integral_mul_const, integral_const_mul, integral_add (integrable_const (1 + ‖a‖)) hnorm]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h3 : 0 ≤ 3 * δ * L := by have := hδ.1; positivity
  nlinarith [mul_le_mul_of_nonneg_left he h3]
end R63L
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false
namespace R63L
open BQPNotInIP.OracleSep
lemma mp_neg : MeasurePreserving (fun z : ℝ => -z) γ γ := by
  refine ⟨measurable_neg, ?_⟩
  have := gaussianReal_map_neg (μ := (0:ℝ)) (v := 1)
  simpa using this
lemma real_Iio_eq (u : ℝ) : γ.real (Iio u) = γ.real (Iic u) := by
  have : γ {u} = 0 := by
    haveI := nullSingletonClass_gaussianReal (μ := (0:ℝ)) (v := 1) one_ne_zero
    exact measure_singleton u
  rw [measureReal_def, measureReal_def, measure_congr (Iio_ae_eq_Iic' this)]
lemma cdf_eq_tail_neg (u : ℝ) : cdf γ u = γ.real (Ioi (-u)) := by
  rw [cdf_eq_real]
  have h1 : γ.real (Ioi (-u)) = γ.real ((fun z : ℝ => -z) ⁻¹' (Ioi (-u))) := by
    rw [measureReal_def, measureReal_def, mp_neg.measure_preimage measurableSet_Ioi.nullMeasurableSet]
  have h2 : (fun z : ℝ => -z) ⁻¹' (Ioi (-u)) = Iio u := by ext z; simp
  rw [h1, h2, real_Iio_eq]
lemma integral_sign_affine (b δ : ℝ) (hδ : 0 < δ) :
    ∫ y, Real.sign (b + δ * y) ∂γ = 2 * cdf γ (b / δ) - 1 := by
  have hpt : ∀ y, Real.sign (b + δ * y) =
      (Ioi (-(b/δ))).indicator (fun _ => (1:ℝ)) y - (Iio (-(b/δ))).indicator (fun _ => (1:ℝ)) y := by
    intro y
    rcases lt_trichotomy (b + δ * y) 0 with h | h | h
    · have hy : y < -(b/δ) := by
        have : b/δ < -y := by rw [div_lt_iff₀ hδ]; linarith
        linarith
      rw [Real.sign_of_neg h, indicator_of_notMem (by simp; linarith), indicator_of_mem (by simpa using hy)]
      ring
    · have hy : y = -(b/δ) := by field_simp; linarith
      rw [h, Real.sign_zero, indicator_of_notMem (by simp [hy]), indicator_of_notMem (by simp [hy])]
      ring
    · have hy : -(b/δ) < y := by
        have : -y < b/δ := by rw [lt_div_iff₀ hδ]; linarith
        linarith
      rw [Real.sign_of_pos h, indicator_of_mem (by simpa using hy), indicator_of_notMem (by simp; linarith)]
      ring
  simp_rw [hpt]
  rw [integral_sub ((integrable_const _).indicator measurableSet_Ioi)
    ((integrable_const _).indicator measurableSet_Iio), integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iio, setIntegral_const, setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  have e1 : γ.real (Ioi (-(b/δ))) = cdf γ (b/δ) := (cdf_eq_tail_neg _).symm
  have e2 : γ.real (Iio (-(b/δ))) = 1 - cdf γ (b/δ) := by
    rw [real_Iio_eq, ← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, e1]
  rw [e1, e2]; ring
lemma coord_law {m : ℕ} (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (τ : ℝ) (hτ : (1:ℝ)/2 ≤ τ ∧ τ ≤ 1) (i : Fin m) :
    (gaussianPair 1 cov).map (fun w => interpolate τ w i) = γ := by
  have h1 : (gaussian m 1).map (fun d => d i) = γ := by
    rw [marginal _ _ Matrix.PosSemidef.one]; simp
  have h2 : (gaussian m cov).map (fun d => d i) = γ := by
    rw [marginal _ _ hcov, hdiag]; simp
  have hpair : (gaussianPair 1 cov).map (fun w => (w.1 i, w.2 i)) = γ.prod γ := by
    unfold gaussianPair
    rw [show γ.prod γ = ((gaussian m 1).map (fun d => d i)).prod ((gaussian m cov).map (fun d => d i)) by
      rw [h1, h2], Measure.map_prod_map _ _ (measurable_pi_apply i) (measurable_pi_apply i)]
    rfl
  have hfun : (fun w : RVec m × RVec m => interpolate τ w i) =
      (fun p : ℝ × ℝ => Real.sqrt τ • p.1 + Real.sqrt (1-τ) • p.2) ∘ (fun w => (w.1 i, w.2 i)) := by
    funext w; simp [interpolate]
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hpair]
  apply rot_law γ (by simp [integral_id_gaussianReal])
  · rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
  · exact Real.sqrt_nonneg _
lemma interpolate_lin {m : ℕ} (τ c δ : ℝ) (p : (RVec m × RVec m) × (RVec m × RVec m)) :
    interpolate τ (c • p.1 + δ • p.2) = c • interpolate τ p.1 + δ • interpolate τ p.2 := by
  ext i; simp [interpolate]; ring
lemma lower {m : ℕ} (F : RVec m → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : ConvexOn ℝ Set.univ F)
    (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (a : RVec m) (τ δ : ℝ)
    (hτ : (1:ℝ)/2 ≤ τ ∧ τ ≤ 1) (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    (∫ z, F (smoothSigns a δ (interpolate τ z)) ∂(gaussianPair 1 cov)) ≤
      (∫ z, F (signs (a + interpolate τ z)) ∂(gaussianPair 1 cov)) := by
  set P := gaussianPair 1 cov with hP
  haveI : IsProbabilityMeasure P := by rw [hP]; unfold gaussianPair; infer_instance
  haveI : IsGaussian P := by rw [hP]; unfold gaussianPair; infer_instance
  set c := Real.sqrt (1 - δ ^ 2) with hcdef
  have hcsq : c ^ 2 + δ ^ 2 = 1 := by
    rw [hcdef, Real.sq_sqrt (by nlinarith)]; ring
  have hFc : Continuous F := hF.continuous
  obtain ⟨CF, hCF⟩ := (cube_compact m).exists_bound_of_continuousOn hFc.continuousOn
  have hrot := rot_law P (pair_center m cov) c δ hcsq hδ.1.le
  have hGm := measurable_interpolate m τ
  let Φ : RVec m → RVec m → ℝ := fun x y => F (signs (a + (c • x + δ • y)))
  have hΦm : Measurable fun q : (RVec m × RVec m) × (RVec m × RVec m) =>
      Φ (interpolate τ q.1) (interpolate τ q.2) :=
    hFc.measurable.comp ((measurable_signs m).comp (by fun_prop))
  have hΦi : Integrable (fun q : (RVec m × RVec m) × (RVec m × RVec m) =>
      Φ (interpolate τ q.1) (interpolate τ q.2)) (P.prod P) :=
    Integrable.of_bound hΦm.aestronglyMeasurable CF (ae_of_all _ fun q => hCF _ (signs_mem _ _))
  have hRHS : ∫ z, F (signs (a + interpolate τ z)) ∂P =
      ∫ ω, ∫ ω', Φ (interpolate τ ω) (interpolate τ ω') ∂P ∂P := by
    rw [← integral_prod _ hΦi]
    conv_lhs => rw [← hrot]
    rw [integral_map (φ := fun p : (RVec m × RVec m) × (RVec m × RVec m) => c • p.1 + δ • p.2)
      ((measurable_fst.const_smul c).add (measurable_snd.const_smul δ)).aemeasurable
      (f := fun z => F (signs (a + interpolate τ z)))
      (hFc.measurable.comp ((measurable_signs m).comp (hGm.const_add a))).aestronglyMeasurable]
    congr 1; funext q
    simp only [Φ, interpolate_lin]
  rw [hRHS]
  have hHm : Measurable fun z : RVec m × RVec m => smoothSigns a δ (interpolate τ z) :=
    (measurable_smoothSigns m a δ).comp hGm
  refine integral_mono (Integrable.of_bound (hFc.measurable.comp hHm).aestronglyMeasurable CF
      (ae_of_all _ fun z => hCF _ (smoothSigns_mem _ _ _ _))) hΦi.integral_prod_left ?_
  intro ω
  set x := interpolate τ ω
  let V : RVec m × RVec m → RVec m := fun ω' => signs (a + (c • x + δ • interpolate τ ω'))
  have hVm : Measurable V := (measurable_signs m).comp (by fun_prop)
  have hVi : Integrable V P := Integrable.of_bound hVm.aestronglyMeasurable 1 (ae_of_all _ fun ω' =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      rw [Real.norm_eq_abs]; exact abs_sign_le _)
  have hVi' : ∀ i, Integrable (fun ω' => V ω' i) P := fun i =>
    Integrable.of_bound ((measurable_pi_apply i).comp hVm).aestronglyMeasurable 1
      (ae_of_all _ fun ω' => by rw [Real.norm_eq_abs]; exact abs_sign_le _)
  have hmean : ∫ ω', V ω' ∂P = smoothSigns a δ x := by
    funext i
    rw [eval_integral hVi' i]
    have hlaw := coord_law cov hcov hdiag τ hτ i
    have : ∫ ω', V ω' i ∂P = ∫ y, Real.sign ((a i + c * x i) + δ * y) ∂((P).map (fun w => interpolate τ w i)) := by
      rw [integral_map (φ := fun w : RVec m × RVec m => interpolate τ w i)
        ((measurable_pi_apply i).comp hGm).aemeasurable
        (f := fun y => Real.sign ((a i + c * x i) + δ * y))
        (measurable_sign.comp (by fun_prop)).aestronglyMeasurable]
      congr 1; funext ω'
      simp only [V, signs, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring_nf
    rw [this, hlaw, integral_sign_affine _ _ hδ.1]
    simp only [smoothSigns, smoothSign, hcdef]
  have hJ := hc.map_integral_le hFc.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _) hVi
    (Integrable.of_bound (hFc.measurable.comp hVm).aestronglyMeasurable CF
      (ae_of_all _ fun ω' => hCF _ (signs_mem _ _)))
  rw [hmean] at hJ
  exact hJ
end R63L
open MeasureTheory ProbabilityTheory Set Filter Topology
set_option autoImplicit false
namespace R63L
open BQPNotInIP.OracleSep
lemma numerics (n : ℕ) (L δ A : ℝ) (hL : 0 ≤ L) (hδ : 0 < δ) (hA : 0 ≤ A) :
    3 * L * δ * (1 + A + 2 * Real.sqrt (2 * Real.log (2 * ((n+1 : ℕ) : ℝ))))
      ≤ 18 * L * δ * (A + Real.sqrt (Real.log (2 * ((n+1 : ℕ) : ℝ)))) := by
  set l := Real.log (2 * ((n+1 : ℕ) : ℝ))
  have hl : Real.log 2 ≤ l := by
    apply Real.log_le_log (by norm_num)
    have : (1:ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    linarith
  have hl2 := Real.log_two_gt_d9
  set s := Real.sqrt l
  set t := Real.sqrt (2 * l)
  have hl0 : 0 ≤ l := by linarith
  have hs2 : s ^ 2 = l := Real.sq_sqrt hl0
  have ht2 : t ^ 2 = 2 * l := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs : 4/5 ≤ s := by nlinarith
  have hts : t ≤ 3/2 * s := by nlinarith
  have hLd : 0 ≤ L * δ := mul_nonneg hL hδ.le
  have key : 1 + A + 2 * t ≤ 6 * (A + s) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key hLd]
end R63L
open BQPNotInIP.OracleSep
theorem solution {m : ℕ} (hm : 0 < m) (F : RVec m → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc : ConvexOn ℝ Set.univ F)
    (L : ℝ) (hgrad : ∀ x ∈ cube m, gradientL1 F x ≤ L)
    (cov : Matrix (Fin m) (Fin m) ℝ) (hcov : cov.PosSemidef)
    (hdiag : ∀ i, cov i i = 1) (a : RVec m) (τ δ : ℝ)
    (hτ : (1:ℝ)/2 ≤ τ ∧ τ ≤ 1) (hδ : 0 < δ ∧ δ ≤ (1:ℝ)/2) :
    let E := (∫ z, F (signs (a + interpolate τ z)) ∂(gaussianPair 1 cov)) -
      (∫ z, F (smoothSigns a δ (interpolate τ z)) ∂(gaussianPair 1 cov))
    0 ≤ E ∧ E ≤ 18*L*δ*(‖a‖ + Real.sqrt (Real.log (2*m))) := by
  intro E
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  constructor
  · have := R63L.lower F hF hc cov hcov hdiag a τ δ hτ hδ
    simp only [E]; linarith
  · have hL0 : 0 ≤ L := by
      have := hgrad 0 (fun i => by simp)
      exact le_trans (Finset.sum_nonneg fun i _ => abs_nonneg _) this
    have h1 := R63L.upper F hF hc L hgrad cov hcov hdiag a τ δ hτ hδ
    have h2 := R63L.numerics n L δ ‖a‖ hL0 hδ.1 (norm_nonneg a)
    simp only [E]
    push_cast at h1 h2 ⊢
    linarith
