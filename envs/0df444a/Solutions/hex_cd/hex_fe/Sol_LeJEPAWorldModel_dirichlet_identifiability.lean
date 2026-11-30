-- Prove2me | solution 1 for LeJEPAWorldModel.dirichlet_identifiability
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:03:26.666568+00:00
-- url     : https://prove2.me/submissions/610221ae-415e-48a0-a75e-e0db0908063c

import Mathlib
import Definitions.hex_4d.hex_3c.Def_LeJEPAWorldModel_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace LeJEPAWorldModel

theorem _root_.solution (N : ℕ) (h : (Fin N → ℝ) → Fin N → ℝ)
    (hdiffeo : IsC1Diffeo h) (hpres : (stdGaussian N).map h = stdGaussian N) (L : ℝ≥0∞)
    (hL : Tendsto (dirichletQuotient N h) (𝓝[>] 0) (𝓝 L))
    (hmin : ∀ h' : (Fin N → ℝ) → Fin N → ℝ, IsC1Diffeo h' →
      (stdGaussian N).map h' = stdGaussian N → ∀ L' : ℝ≥0∞,
        Tendsto (dirichletQuotient N h') (𝓝[>] 0) (𝓝 L') → L ≤ L') :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin N) ℝ, ∀ z, h z = Q.mulVec z := by
  have hid : IsC1Diffeo (id : (Fin N → ℝ) → (Fin N → ℝ)) :=
    ⟨contDiff_id, id, contDiff_id, fun _ => rfl, fun _ => rfl⟩
  have upper (hidLim : Tendsto (dirichletQuotient N id) (𝓝[>] 0) (𝓝 (N : ℝ≥0∞))) :
      L ≤ N := hmin id hid (Measure.map_id) N hidLim
  have increments (z η : Fin N → ℝ) (e : ℝ) (he : 0 ≤ e) :
      sqNorm (id (z + Real.sqrt e • η) - id z) = e * sqNorm η := by
    simp only [id_eq, add_sub_cancel_left, sqNorm, Pi.smul_apply, smul_eq_mul,
      mul_pow, Real.sq_sqrt he, Finset.mul_sum]
  letI : IsProbabilityMeasure (stdGaussian N) := by unfold stdGaussian; infer_instance
  have second : ∫ x : ℝ, x^2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa using hv
  have sqInt (i : Fin N) : Integrable (fun z : Fin N → ℝ => z i ^ 2) (stdGaussian N) := by
    apply integrable_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x^2)
    exact integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) 2
  have moment : ∫⁻ z, ENNReal.ofReal (sqNorm z) ∂stdGaussian N = N := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (f := fun z : Fin N → ℝ => sqNorm z) (integrable_finsetSum _ fun i _ => sqInt i)
      (ae_of_all _ fun z => Finset.sum_nonneg fun i _ => sq_nonneg _)]
    unfold sqNorm
    rw [integral_finsetSum _ fun i _ => sqInt i]
    have c (i : Fin N) : ∫ z, z i ^ 2 ∂stdGaussian N = 1 :=
      (integral_comp_eval (i := i) (μ := fun _ : Fin N => gaussianReal 0 1)
        (f := fun x : ℝ => x^2) (by fun_prop)).trans second
    simp [c]
  have q (e : ℝ) (he : 0 < e) : dirichletQuotient N id e = N := by
    unfold dirichletQuotient
    simp_rw [increments _ _ e he.le, ENNReal.ofReal_mul he.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod (f := fun p : (Fin N → ℝ) × (Fin N → ℝ) => ENNReal.ofReal (sqNorm p.2)) (by unfold sqNorm; fun_prop)]
    simp [moment, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/e), he.ne']
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr he.le), inv_mul_cancel₀ he.ne', ENNReal.ofReal_one, one_mul]
  have bound : L ≤ N := upper ((tendsto_congr' (eventually_mem_nhdsWithin.mono
    fun e he => q e he)).mpr tendsto_const_nhds)
  let F (e : ℝ) (p : (Fin N → ℝ) × (Fin N → ℝ)) :=
    ENNReal.ofReal (sqNorm ((Real.sqrt e)⁻¹ • (h (p.1 + Real.sqrt e • p.2) - h p.1)))
  have hc : Continuous h := hdiffeo.1.continuous
  have cn : Continuous (fun v : Fin N → ℝ => ENNReal.ofReal (sqNorm v)) := by
    apply ENNReal.continuous_ofReal.comp
    unfold sqNorm
    fun_prop
  have hm (e : ℝ) : Measurable (F e) := by
    apply Continuous.measurable
    apply cn.comp
    fun_prop
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun e he => Real.sqrt_pos.2 he⟩
  have point (p : (Fin N → ℝ) × (Fin N → ℝ)) :
      Tendsto (fun e => F e p) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (sqNorm (fderiv ℝ h p.1 p.2)))) := by
    have hd := (hdiffeo.1.differentiable (by norm_num)).differentiableAt (x := p.1)
    exact cn.continuousAt.tendsto.comp ((hd.hasFDerivAt.hasLineDerivAt (v := p.2)).tendsto_slope_zero_right.comp hs)
  have factor (e : ℝ) (he : 0 < e) (v : Fin N → ℝ) :
      sqNorm ((Real.sqrt e)⁻¹ • v) = (1 / e) * sqNorm v := by
    simp [sqNorm, Pi.smul_apply, mul_pow, inv_pow, Real.sq_sqrt he.le, Finset.mul_sum]
  have integralF (e : ℝ) (he : 0 < e) :
      ∫⁻ p, F e p ∂((stdGaussian N).prod (stdGaussian N)) = dirichletQuotient N h e := by
    simp only [F, factor e he, ENNReal.ofReal_mul (by positivity : 0 ≤ 1/e)]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have lower : ∫⁻ p, ENNReal.ofReal (sqNorm (fderiv ℝ h p.1 p.2))
      ∂((stdGaussian N).prod (stdGaussian N)) ≤ L := by
    have lim : Tendsto (fun e => ∫⁻ p, F e p ∂((stdGaussian N).prod (stdGaussian N))) (𝓝[>] (0 : ℝ)) (𝓝 L) := (tendsto_congr' (eventually_mem_nhdsWithin.mono fun e he =>
      integralF e he)).mpr hL
    simpa only [fun p => (point p).liminf_eq, lim.liminf_eq] using
      (lintegral_liminf_le (μ := (stdGaussian N).prod (stdGaussian N)) (u := 𝓝[>] 0) hm)
  classical
  let μ := stdGaussian N
  have coord (i : Fin N) : MemLp (fun z : Fin N → ℝ => z i) 2 μ :=
    (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
  have gram (i j : Fin N) : ∫ z, z i * z j ∂μ = if i=j then 1 else 0 := by
    by_cases eq : i=j
    · subst j
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id'.aemeasurable] at hv
      simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hv
      simpa only [μ, stdGaussian, if_true, pow_two] using
        (integral_comp_eval (i := i) (μ := fun _ : Fin N => gaussianReal 0 1)
          (f := fun x : ℝ => x^2) (by fun_prop)).trans hv
    · have ind : iIndepFun (fun (k : Fin N) (z : Fin N → ℝ) => z k) μ :=
        iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
      rw [(ind.indepFun eq).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable]
      simp [eq, μ, stdGaussian, integral_eval]
  have mixed (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
      ∫ z, A.mulVec z i * z j ∂μ = A i j := by
    simp_rw [Matrix.mulVec_apply_eq_sum, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, gram, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    · intro k _
      exact ((coord k).integrable_mul (coord j)).const_mul _ 
  have linL2 (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
      MemLp (fun z => A.mulVec z i) 2 μ := by
    simp_rw [Matrix.mulVec_apply_eq_sum]
    exact memLp_finsetSum Finset.univ (fun k _ => (coord k).const_mul (A i k))

  have rowSq (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
      ∫ z, A.mulVec z i ^ 2 ∂μ = ∑ j, A i j ^ 2 := by
    have expand (z : Fin N → ℝ) : A.mulVec z i ^ 2 =
        ∑ k, A i k * (A.mulVec z i * z k) := by
      rw [pow_two]
      conv_lhs => rhs; rw [Matrix.mulVec_apply_eq_sum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [expand]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, mixed, pow_two]
    · exact fun j _ => ((linL2 A i).integrable_mul (coord j)).const_mul _
  let J (z : Fin N → ℝ) := LinearMap.toMatrix' (fderiv ℝ h z).toLinearMap
  have jm (z v : Fin N → ℝ) : (J z).mulVec v = fderiv ℝ h z v :=
    LinearMap.toMatrix'_mulVec _ _
  have innerJ (z : Fin N → ℝ) : ∫⁻ v, ENNReal.ofReal (sqNorm (fderiv ℝ h z v)) ∂μ =
      ENNReal.ofReal (∑ i, ∑ j, J z i j ^ 2) := by
    simp_rw [← jm, sqNorm]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_finsetSum _ fun i _ => (linL2 (J z) i).integrable_sq)
      (ae_of_all _ fun v => Finset.sum_nonneg fun i _ => sq_nonneg _)]
    rw [integral_finsetSum _ fun i _ => (linL2 (J z) i).integrable_sq]
    simp_rw [rowSq]
  have energy : ∫⁻ z, ENNReal.ofReal (∑ i, ∑ j, J z i j ^ 2) ∂μ ≤ N := by
    have cd : Continuous (fderiv ℝ h) := hdiffeo.1.continuous_fderiv (by norm_num)
    have cm : Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        ENNReal.ofReal (sqNorm (fderiv ℝ h p.1 p.2))) := by
      apply cn.comp
      fun_prop
    rw [lintegral_prod _ cm.measurable.aemeasurable] at lower
    simp_rw [← innerJ]
    exact lower.trans bound
  let d (x : Fin N → ℝ) := ∏ i, gaussianPDFReal 0 1 (x i)
  let D (x : Fin N → ℝ) := ENNReal.ofReal (d x)
  have dp (x) : 0 < d x :=
    Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ one_ne_zero
  have density : μ = volume.withDensity D := by
    apply Measure.pi_eq
    intro s hs
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
    simp only [D, d]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 1).restrict (s := s i)))
      (ae_of_all _ fun x => (dp x).le),
      integral_fintype_prod_eq_prod (fun _ : Fin N => gaussianPDFReal 0 1)]
    simp_rw [gaussianReal_apply_eq_integral _ one_ne_zero]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun x => gaussianPDFReal_nonneg _ _ x
  obtain ⟨g, cg, gl, gr⟩ := hdiffeo.2
  let H : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) :=
    { toFun := h, invFun := g, left_inv := gl, right_inv := gr,
      continuous_toFun := hc, continuous_invFun := cg.continuous }
  let K (z : Fin N → ℝ) := ENNReal.ofReal |(fderiv ℝ h z).det| * D (h z)
  have changeDensity : volume.withDensity K = volume.withDensity D := by
    ext s hs
    have hs' : MeasurableSet (h '' s) := H.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hs
    have img : μ (h '' s) = μ s := by
      calc
        _ = μ.map h (h '' s) := by rw [show μ.map h = μ from hpres]
        _ = _ := by rw [Measure.map_apply hc.measurable hs', Set.preimage_image_eq _ gl.injective]
    rw [density, withDensity_apply _ hs', withDensity_apply _ hs] at img
    rw [withDensity_apply _ hs, withDensity_apply _ hs, ← img]
    exact (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun z _ => ((hdiffeo.1.differentiable (by norm_num)).differentiableAt (x := z)).hasFDerivAt.hasFDerivWithinAt)
      gl.injective.injOn D).symm
  have cD : Continuous D := by
    apply ENNReal.continuous_ofReal.comp
    unfold d gaussianPDFReal
    fun_prop
  have cdJ : Continuous (fderiv ℝ h) := hdiffeo.1.continuous_fderiv (by norm_num)
  have cK : Continuous K := by
    have cd : Continuous d := by unfold d gaussianPDFReal; fun_prop
    unfold K D
    simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.continuous_ofReal.comp (((ContinuousLinearMap.continuous_det.comp cdJ).abs).mul (cd.comp hc))
  have KD : K = D := Measure.eq_of_ae_eq
    ((withDensity_eq_iff_of_sigmaFinite cK.measurable.aemeasurable cD.measurable.aemeasurable).mp changeDensity) cK cD
  have detpdf (z) : |(J z).det| * d (h z) = d z := by
    have eq := congrArg ENNReal.toReal (congrFun KD z)
    simpa only [K, D, J, LinearMap.det_toMatrix', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (dp _).le] using eq
  have detpos (z) : 0 < |(J z).det| := by
    have := dp z
    rw [← detpdf] at this
    exact pos_of_mul_pos_left this (dp _).le
  have logd (z) : Real.log (d z) =
      N * Real.log (Real.sqrt (2 * Real.pi))⁻¹ - sqNorm z / 2 := by
    unfold d sqNorm
    rw [Real.log_prod fun i _ => (gaussianPDFReal_pos _ _ _ one_ne_zero).ne']
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
      Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 (show 0 < 2 * Real.pi by positivity)).ne') (Real.exp_ne_zero _),
      Real.log_exp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
    ring
  have jac (z) : 2 * Real.log |(J z).det| = sqNorm (h z) - sqNorm z := by
    have eq := congrArg Real.log (detpdf z)
    rw [Real.log_mul (detpos z).ne' (dp _).ne', logd, logd] at eq
    linarith
  let E (z : Fin N → ℝ) := ∑ i, ∑ j, J z i j ^ 2
  let defect (z : Fin N → ℝ) := E z - N - (sqNorm (h z) - sqNorm z)
  have rigidity (z) : 0 ≤ defect z ∧ (defect z = 0 → J z * (J z).transpose = 1) := by
    let A := J z
    let B := A * A.transpose
    have ps : B.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
    let u := ps.isHermitian.eigenvalues
    have prodU : ∏ i, u i = |A.det| ^ 2 := by
      have eq := ps.isHermitian.det_eq_prod_eigenvalues
      simpa [B, u, Matrix.det_mul, sq_abs, pow_two] using eq.symm
    have up (i) : 0 < u i := by
      refine lt_of_le_of_ne (ps.eigenvalues_nonneg i) ?_
      intro eq
      have hz : ∏ j, u j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) eq.symm
      rw [prodU] at hz
      exact (pow_pos (detpos z) 2).ne' hz
    have sumU : ∑ i, u i = E z := by
      simpa [B, E, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, pow_two] using
        ps.isHermitian.trace_eq_sum_eigenvalues.symm
    have logs : ∑ i, Real.log (u i) = sqNorm (h z) - sqNorm z := by
      rw [← Real.log_prod (fun i _ => (up i).ne'), prodU, Real.log_pow]
      exact jac z
    have df : defect z = ∑ i, (u i - 1 - Real.log (u i)) := by
      simp [defect, Finset.sum_sub_distrib, sumU, logs]
    have nn (i) : 0 ≤ u i - 1 - Real.log (u i) := sub_nonneg.mpr (Real.log_le_sub_one_of_pos (up i))
    rw [df]
    refine ⟨Finset.sum_nonneg fun i _ => nn i, fun hz => ?_⟩
    have all1 (i) : u i = 1 := by
      by_contra ne
      have ht := Real.log_lt_sub_one_of_pos (up i) ne
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp hz i (Finset.mem_univ i)
      linarith
    change B = 1
    rw [ps.isHermitian.spectral_theorem]
    have eq : RCLike.ofReal ∘ ps.isHermitian.eigenvalues = (fun _ => (1 : ℝ)) :=
      funext fun i => all1 i
    rw [eq, Matrix.diagonal_one, map_one]
  have cE : Continuous E := by
    unfold E J
    simp only [LinearMap.toMatrix'_apply]
    change Continuous (fun z => ∑ i, ∑ j, (fderiv ℝ h z (Pi.single j 1) i)^2)
    fun_prop
  have posE (z) : 0 ≤ E z := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have intE : Integrable E μ := ⟨cE.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ posE)).mpr (lt_of_le_of_lt energy (by simp))⟩
  have meanE : ∫ z, E z ∂μ ≤ N := by
    rw [← ofReal_integral_eq_lintegral_ofReal intE (ae_of_all _ posE)] at energy
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (N : ℝ))).mp (by simpa using energy)
  have pr : MeasurePreserving h μ μ := ⟨hc.measurable, hpres⟩
  have intS : Integrable (fun z : Fin N → ℝ => sqNorm z) μ :=
    integrable_finsetSum _ fun i _ => sqInt i
  have intH : Integrable (fun z => sqNorm (h z)) μ := pr.integrable_comp_of_integrable intS
  have av := pr.integral_comp H.toMeasurableEquiv.measurableEmbedding (fun z => sqNorm z)
  letI : IsProbabilityMeasure μ := by change IsProbabilityMeasure (stdGaussian N); infer_instance
  have ae0 : defect =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun z => (rigidity z).1)
      ((intE.sub (integrable_const (N : ℝ))).sub (intH.sub intS))).mp
    apply le_antisymm _ (integral_nonneg fun z => (rigidity z).1)
    change ∫ z, E z - (N : ℝ) - (sqNorm (h z) - sqNorm z) ∂μ ≤ 0
    rw [integral_sub (f := fun z => E z - (N : ℝ)) (g := fun z => sqNorm (h z) - sqNorm z) (intE.sub (integrable_const _)) (intH.sub intS), integral_sub intE (integrable_const (N : ℝ)),
      integral_sub intH intS, av, sub_self, sub_zero]
    simpa using sub_nonpos.mpr meanE
  have vol0 : defect =ᵐ[volume] 0 := by
    rw [density, EventuallyEq, ae_withDensity_iff cD.measurable] at ae0
    exact ae0.mono fun z hz => hz (ENNReal.ofReal_pos.mpr (dp z)).ne'
  have cs : Continuous (fun z : Fin N → ℝ => sqNorm z) := by unfold sqNorm; fun_prop
  have ort (z) : J z * (J z).transpose = 1 :=
    (rigidity z).2 (congrFun (Measure.eq_of_ae_eq vol0 ((cE.sub continuous_const).sub ((cs.comp hc).sub cs)) continuous_zero) z)
  have normEq (z) : sqNorm (h z) = sqNorm z := by
    have dt := congrArg Matrix.det (ort z)
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at dt
    have ab : |(J z).det| = 1 := by
      nlinarith [sq_abs (J z).det, abs_nonneg (J z).det]
    have := jac z
    rw [ab, Real.log_one, mul_zero] at this
    linarith
  have radial (z : Fin N → ℝ) : (fderiv ℝ h z) z = h z := by
    have grad : (J z).transpose.mulVec (h z) = z := by
      ext j
      let v : Fin N → ℝ := Pi.single j 1
      have path : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have imagePath : HasDerivAt (fun t : ℝ => h (z + t • v)) (fderiv ℝ h z v) 0 := by
        have deriv := (hdiffeo.1.differentiable (by norm_num)).differentiableAt (x := z + (0 : ℝ) • v)
        simpa [Function.comp_def] using! deriv.hasFDerivAt.comp_hasDerivAt 0 path
      have sqPath {f : ℝ → Fin N → ℝ} {w} (hf : HasDerivAt f w 0) :
          HasDerivAt (fun t => sqNorm (f t)) (2 * ∑ i, f 0 i * w i) 0 := by
        have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
          (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hf i))
        simpa [sqNorm, pow_two, Finset.mul_sum, mul_comm, mul_two] using hh
      have lhs := sqPath imagePath
      simp only [normEq, zero_smul, add_zero] at lhs
      have dd := lhs.unique (sqPath path)
      simp only [zero_smul, add_zero, ← jm, v, Matrix.mulVec_single_one, Matrix.col_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at dd
      change ∑ k, J z k j * h z k = z j
      rw [Finset.sum_congr rfl (fun i _ => mul_comm (J z i j) (h z i))]
      linarith
    calc
      _ = (J z).mulVec z := (jm z z).symm
      _ = (J z).mulVec ((J z).transpose.mulVec (h z)) := congrArg (J z).mulVec grad.symm
      _ = _ := by rw [Matrix.mulVec_mulVec, ort, Matrix.one_mulVec]
  have hzero : h 0 = 0 := by
    simpa using (radial 0).symm
  refine ⟨J 0, (Matrix.mem_orthogonalGroup_iff _ _).mpr (ort 0), fun z => ?_⟩
  ext i
  let k (t : ℝ) := h (t • z) i / t
  have dk (t : ℝ) (ht : 0 < t) : HasDerivAt k 0 t := by
    have path : HasDerivAt (fun s : ℝ => s • z) z t := by simpa using (hasDerivAt_id t).smul_const z
    have deriv := (hdiffeo.1.differentiable (by norm_num)).differentiableAt (x := t • z)
    have Ht := (hasDerivAt_pi.mp (deriv.hasFDerivAt.comp_hasDerivAt t path) i).div (hasDerivAt_id t) ht.ne'
    have r := congrFun (radial (t • z)) i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at r
    simpa [k, Pi.div_def, id_eq, Function.comp_def, mul_comm, r] using! Ht
  have cons (t : ℝ) (ht : 0 < t) : k t = k 1 :=
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
      (fun x hx => (dk x hx).differentiableAt.differentiableWithinAt) (fun x hx => (dk x hx).deriv) ht (show (0 : ℝ) < 1 by norm_num)
  have lim1 : Tendsto k (𝓝[>] 0) (𝓝 (h z i)) := by
    have e : k =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => h z i) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [k, one_smul, div_one] using cons t ht
    exact (tendsto_congr' e).mpr tendsto_const_nhds
  have hd := (hdiffeo.1.differentiable (by norm_num)).differentiableAt (x := 0)
  have lim2 := (continuous_apply i).continuousAt.tendsto.comp
    (hd.hasFDerivAt.hasLineDerivAt z).tendsto_slope_zero_right
  apply tendsto_nhds_unique lim1
  simpa [k, Function.comp_def, hzero, div_eq_inv_mul, jm] using lim2

end LeJEPAWorldModel
