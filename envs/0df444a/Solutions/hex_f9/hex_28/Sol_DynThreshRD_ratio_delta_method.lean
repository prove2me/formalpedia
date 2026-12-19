-- Prove2me | solution 1 for DynThreshRD.ratio_delta_method
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:25:51.101123+00:00
-- url     : https://prove2.me/submissions/51614ea5-eb85-4d72-ad67-3ca482fbe1c5

import Definitions.hex_e1.hex_a2.Def_DynThreshRD_Asymptotics
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
noncomputable section

-- Varying-domain adaptation of Mathlib's tendstoInDistribution_of_tendstoInMeasure_sub.
private lemma transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X Y : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z μ μ')
    (hXY : ∀ ε > 0, Tendsto (fun n => μ n {ω | ε ≤ ‖Y n ω - X n ω‖}) atTop (𝓝 0))
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) : TendstoInDistribution Y atTop Z μ μ' := by
  have hZ : AEMeasurable Z μ' := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) (μ i) := hXZ.forall_aemeasurable
  let x₀ : ℝ := 0
  refine ⟨hY, hZ, ?_⟩
  -- We show convergence in distribution by verifying the convergence of integrals of any bounded
  -- Lipschitz function `F`
  suffices ∀ (F : ℝ → ℝ) (hF_bounded : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (hF_lip : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂((μ n).map (Y n))) atTop (𝓝 (∫ ω, F ω ∂(μ'.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  -- If `F` is 0-Lipschitz, then it is constant, and all integrals are equal to that constant
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]
    have h_prob n : IsProbabilityMeasure ((μ n).map (Y n)) := Measure.isProbabilityMeasure_map (hY n)
    have : IsProbabilityMeasure (μ'.map Z) := Measure.isProbabilityMeasure_map hZ
    simpa using! tendsto_const_nhds
  -- now `F` is `L`-Lipschitz with `L > 0`
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in atTop, |∫ ω, F ω ∂((μ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)| < L * ε by
    intro ε hε
    convert! this (ε / L) (by positivity)
    field_simp
  intro ε hε
  -- We cut the difference into three pieces, two of which are small by the convergence assumptions
  have h_le n : |∫ ω, F ω ∂((μ n).map (Y n)) - ∫ ω, F ω ∂(μ'.map Z)|
      ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)| := by
    refine (abs_sub_le (∫ ω, F ω ∂((μ n).map (Y n))) (∫ ω, F ω ∂((μ n).map (X n)))
      (∫ ω, F ω ∂(μ'.map Z))).trans ?_
    gcongr
    -- `⊢ |∫ ω, F ω ∂(μ.map (Y n)) - ∫ ω, F ω ∂(μ.map (X n))|`
    -- `    ≤ L * (ε / 2) + M * μ.real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}`
    -- We prove integrability of the functions involved to be able to manipulate the integrals.
    have h_int_Y : Integrable (fun x ↦ F (Y n x)) (μ n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (Y n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
    have h_int_X : Integrable (fun x ↦ F (X n x)) (μ n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (X n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
    have h_int_sub : Integrable (fun a ↦ ‖F (Y n a) - F (X n a)‖) (μ n) := by
      rw [integrable_norm_iff (by fun_prop)]
      exact h_int_Y.sub h_int_X
    -- Now we prove the inequality
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc ‖∫ a, F (Y n a) - F (X n a) ∂(μ n)‖
    _ ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂(μ n) := norm_integral_le_integral_norm _
    -- Either `‖Y n x - X n x‖` is smaller than `ε / 2`, or it is not
    _ = ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, ‖F (Y n a) - F (X n a)‖ ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, ‖F (Y n a) - F (X n a)‖ ∂(μ n) := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ h_int_sub
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    -- If it is smaller, we use the Lipschitz property of `F`
    -- If not, we use the boundedness of `F`.
    _ ≤ ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, L * (ε / 2) ∂(μ n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, M ∂(μ n) := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun x hx ↦ hF_lip.norm_sub_le_of_le hx.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
        rw [← dist_eq_norm]
        convert!
          hF_bounded _
            _
              -- The goal is now a simple computation

    -- The goal is now a simple computation
    _ = L * (ε / 2) * (μ n).real {x | ‖Y n x - X n x‖ < ε / 2}
        + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      rw [mul_assoc]
      gcongr
      grw [measureReal_le_one, mul_one]
  -- We finally show that the right-hand side tends to `L * ε / 2`, which is smaller than `L * ε`
  have h_tendsto :
      Tendsto (fun n ↦ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) atTop (𝓝 (L * ε / 2)) := by
    suffices Tendsto (fun n ↦ L * (ε / 2) + M * (μ n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((μ n).map (X n)) - ∫ ω, F ω ∂(μ'.map Z)|) atTop (𝓝 (L * ε / 2 + M * 0 + 0)) by
      simpa
    refine (Tendsto.add ?_ (Tendsto.const_mul _ ?_)).add ?_
    · rw [mul_div_assoc]
      exact tendsto_const_nhds
    · exact ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp (hXY (ε / 2) (by positivity))
    · replace hXZ := hXZ.tendsto
      simp_rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hXZ
      simpa [tendsto_iff_dist_tendsto_zero] using! hXZ F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn using (h_le n).trans_lt hn


private lemma gaussianContrast (a b : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S).map
      (fun v => a * v 0 + b * v 1) =
    DynThreshRD.normal0 (a^2 * S 0 0 + 2*a*b*S 0 1 + b^2 * S 1 1) := by
  let w := DynThreshRD.pair a b
  let L := innerSL ℝ w
  have heq : (fun v : EuclideanSpace ℝ (Fin 2) => a * v 0 + b * v 1) = L := by
    funext v
    simp [L, w, DynThreshRD.pair, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [heq, IsGaussian.map_eq_gaussianReal, ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
  simp only [integral_id_multivariateGaussian, map_zero]
  unfold DynThreshRD.normal0
  congr 2
  change Var[fun u => inner ℝ w u; multivariateGaussian 0 S] = _
  rw [← covarianceBilin_self IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS]
  have hsym : S 1 0 = S 0 1 := by simpa using congrFun (congrFun hS.isHermitian.eq 0) 1
  simp [w, DynThreshRD.pair, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]
  ring

-- Tightness on the line in the form needed to control products of errors.
private def BoundedProb {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, μ n {ω | C < |X n ω|} ≤ δ

private lemma bounded_law {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} (H : TendstoInDistribution X atTop Z μ μ') :
    BoundedProb μ X := by
  let p (n : ℕ) : ProbabilityMeasure ℝ := ⟨(μ n).map (X n), Measure.isProbabilityMeasure_map (H.forall_aemeasurable n)⟩
  have hc := H.tendsto.isCompact_insert_range
  have hcompact : IsCompact (closure (Set.range p)) := hc.of_isClosed_subset isClosed_closure
    (closure_minimal (Set.subset_insert _ _) hc.isClosed)
  have ht := tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_of_isCompact_closure hcompact)
  intro δ hδ
  obtain ⟨C,hC0,hC⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually_lt_const hδ)).exists
  refine ⟨C,hC0,Eventually.of_forall fun n => ?_⟩
  have hmem : (p n : Measure ℝ) ∈ {((m : ProbabilityMeasure ℝ) : Measure ℝ) | m ∈ Set.range p} :=
    ⟨p n, ⟨n,rfl⟩, rfl⟩
  have hle := (le_iSup_of_le (p n : Measure ℝ) (le_iSup_of_le hmem le_rfl)).trans hC.le
  change (μ n).map (X n) {x | C < ‖x‖} ≤ δ at hle
  rwa [Measure.map_apply_of_aemeasurable (H.forall_aemeasurable n) (measurableSet_lt measurable_const measurable_norm)] at hle

open DynThreshRD
section
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
private lemma bounded_add {X Y : ∀ n, Ω n → ℝ} (hx : BoundedProb μ X) (hy : BoundedProb μ Y) :
    BoundedProb μ (fun n ω => X n ω + Y n ω) := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := by simp [hδ.ne']
  obtain ⟨a,ha,he⟩ := hx _ hhalf
  obtain ⟨b,hb,hf⟩ := hy _ hhalf
  refine ⟨a+b,add_pos ha hb,?_⟩
  filter_upwards [he,hf] with n hn hm
  apply le_trans _ ((add_le_add hn hm).trans (ENNReal.add_halves δ).le)
  apply le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  change a < |X n ω| ∨ b < |Y n ω|
  change a+b < |X n ω + Y n ω| at hω
  by_contra! hneg
  linarith [abs_add_le (X n ω) (Y n ω), hneg.1, hneg.2]

private lemma bounded_of_cip {X : ∀ n, Ω n → ℝ} (hx : ConvInProb μ X 0) : BoundedProb μ X := by
  intro δ hδ
  refine ⟨1,one_pos,?_⟩
  filter_upwards [(hx 1 one_pos).eventually_lt_const hδ] with n hn
  exact (measure_mono fun ω hω => by simpa using (le_of_lt hω : 1 ≤ |X n ω|)).trans hn.le

private lemma cip_tight_mul {X Y : ∀ n, Ω n → ℝ} (hx : BoundedProb μ X) (hy : ConvInProb μ Y 0) :
    ConvInProb μ (fun n ω => X n ω * Y n ω) 0 := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hhalf : 0 < δ / 2 := by simp [hδ.ne']
  obtain ⟨C,hC,he⟩ := hx _ hhalf
  filter_upwards [he,(hy (ε/C) (div_pos hε hC)).eventually_lt_const hhalf] with n hn hm
  apply le_trans _ ((add_le_add hn hm.le).trans (ENNReal.add_halves δ).le)
  apply le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  change C < |X n ω| ∨ ε / C ≤ |Y n ω - 0|
  simp only [Set.mem_ofPred_eq,sub_zero, abs_mul] at hω
  rw [sub_zero]
  by_contra! hn
  have := (mul_le_mul_of_nonneg_right hn.1 (abs_nonneg (Y n ω))).trans_lt
    (mul_lt_mul_of_pos_left hn.2 hC)
  rw [mul_div_cancel₀ _ hC.ne'] at this
  linarith
end

namespace Delta
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
theorem cip_map {ι : Type*} [Fintype ι] (X : ι → ∀ n, Ω n → ℝ) (x : ι → ℝ)
    (hX : ∀ i, ConvInProb μ (X i) (x i)) (g : (ι → ℝ) → ℝ) (hg : ContinuousAt g x) :
    ConvInProb μ (fun n ω => g (fun i => X i n ω)) (g x) := by
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hg ε hε
  have hsub : ∀ n, {ω | ε ≤ |g (fun i => X i n ω) - g x|} ⊆
      ⋃ i, {ω | δ / 2 ≤ |X i n ω - x i|} := by
    intro n ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hd : dist (fun i => X i n ω) x < δ := by
      refine lt_of_le_of_lt ((dist_pi_le_iff (by linarith)).2 fun i => ?_) (by linarith : δ / 2 < δ)
      rw [Real.dist_eq]; exact (hcon i).le
    have := hδg hd
    rw [Real.dist_eq] at this
    exact absurd hω (by simp only [Set.mem_ofPred_eq, not_le]; exact this)
  have hlim : Tendsto (fun n => ∑ i, μ n {ω | δ / 2 ≤ |X i n ω - x i|}) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∑ _i : ι, 0 by simp]
    exact tendsto_finsetSum _ fun i _ => hX i (δ / 2) (by linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_iUnion_fintype_le _ _)
theorem cip_congr {X Y : ∀ n, Ω n → ℝ} {x : ℝ} (hY : ConvInProb μ Y x)
    (hXY : Tendsto (fun n => μ n {ω | X n ω ≠ Y n ω}) atTop (𝓝 0)) : ConvInProb μ X x := by
  intro ε hε
  have hsub : ∀ n, {ω | ε ≤ |X n ω - x|} ⊆ {ω | X n ω ≠ Y n ω} ∪ {ω | ε ≤ |Y n ω - x|} := by
    intro n ω hω
    by_cases h : X n ω = Y n ω
    · right; simpa [Set.mem_ofPred_eq, ← h] using hω
    · left; exact h
  have := hXY.add (hY ε hε)
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)
theorem cip_const_mul {X : ∀ n, Ω n → ℝ} {x : ℝ} (a : ℝ) (hX : ConvInProb μ X x) :
    ConvInProb μ (fun n ω => a * X n ω) (a * x) := by
  have := cip_map (ι := Unit) (fun _ => X) (fun _ => x) (fun _ => hX) (fun y => a * y ())
    ((continuous_const.mul (continuous_apply ())).continuousAt)
  simpa using this
theorem cip_add {X Y : ∀ n, Ω n → ℝ} {x y : ℝ} (hX : ConvInProb μ X x) (hY : ConvInProb μ Y y) :
    ConvInProb μ (fun n ω => X n ω + Y n ω) (x + y) := by
  have := cip_map (ι := Bool) (fun b => if b then X else Y) (fun b => if b then x else y)
    (fun b => by cases b <;> simpa) (fun v => v true + v false) (by fun_prop)
  simpa using this
end Delta

private lemma bounded_eq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ}
    (h : ∀ᶠ n in atTop, X n = Y n) (hb : BoundedProb μ X) : BoundedProb μ Y := by
  intro δ hδ
  obtain ⟨C,hC,he⟩ := hb δ hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [he,h] with n hn heq
  rwa [← heq]

private lemma bandwidth_bound (h : ℕ → ℝ) (hp : ∀ n, 0 < h n)
    (hO : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Real.sqrt ((n:ℝ) * h n) * h n ^ 2 ≤ C := by
  obtain ⟨c,hc,hb⟩ := isBigO_iff'.1 hO
  refine ⟨Real.sqrt (c^5), Real.sqrt_pos.2 (pow_pos hc _), ?_⟩
  filter_upwards [hb, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  simp only [Real.norm_eq_abs,abs_of_pos (hp n),abs_of_pos (Real.rpow_pos_of_pos hn' _)] at hn
  have hb5 := pow_le_pow_left₀ (hp n).le hn 5
  rw [mul_pow, ← Real.rpow_mul_natCast hn'.le] at hb5
  norm_num at hb5
  have hb' : (n : ℝ) * h n ^ 5 ≤ c ^ 5 := by
    simp only [Real.rpow_neg_one, zpow_neg_one] at hb5
    rw [← div_eq_mul_inv, le_div_iff₀ hn'] at hb5
    simpa [mul_comm] using hb5
  have hs := Real.sq_sqrt (mul_nonneg hn'.le (hp n).le)
  have hs' := Real.sq_sqrt (pow_nonneg hc.le 5)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  calc (Real.sqrt ((n:ℝ)*h n)*h n^2)^2 = (Real.sqrt ((n:ℝ)*h n))^2 * h n^4 := by ring
    _ ≤ _ := by rw [hs,hs']; nlinarith only [hb']

theorem solution {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (h : ℕ → ℝ) (hpos : ∀ n, 0 < h n)
    (hO : h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5)))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (X Y U V rx ry : ∀ n, Ω n → ℝ) (x y bx byy : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hXm : ∀ n, Measurable (X n)) (hYm : ∀ n, Measurable (Y n))
    (hX : ∀ n ω, X n ω = x + bx * h n ^ 2 + U n ω / Real.sqrt ((n : ℝ) * h n) + rx n ω)
    (hY : ∀ n ω, Y n ω = y + byy * h n ^ 2 + V n ω / Real.sqrt ((n : ℝ) * h n) + ry n ω)
    (hS : S.PosSemidef) (hUV : ConvInDistNormal2 μ U V S)
    (hrx : LittleOP μ rx (fun n => ((n : ℝ) * h n) ^ (-(1 : ℝ) / 2)))
    (hry : LittleOP μ ry (fun n => ((n : ℝ) * h n) ^ (-(1 : ℝ) / 2)))
    (hy : y ≠ 0) :
    ConvInDistNormal μ
      (fun n ω => Real.sqrt ((n : ℝ) * h n) *
        (X n ω / Y n ω - x / y - h n ^ 2 * (bx / y - x * byy / y ^ 2)))
      (1 / y ^ 2 * (S 0 0 + x ^ 2 / y ^ 2 * S 1 1 - 2 * x / y * S 0 1)) := by
  let s (n : ℕ) := Real.sqrt ((n : ℝ) * h n)
  have hs0 : ∀ᶠ n in atTop, 0 < s n := (hnh.eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 hn
  have hsTop : Tendsto s atTop atTop := Real.tendsto_sqrt_atTop.comp hnh
  have hr {r : ∀ n, Ω n → ℝ} (hr : LittleOP μ r (fun n => ((n : ℝ) * h n) ^ (-(1 : ℝ) / 2))) :
      ConvInProb μ (fun n ω => s n * r n ω) 0 := by
    intro ε hε
    apply (hr ε hε).congr'
    filter_upwards [hs0] with n hn
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq,sub_zero,abs_mul,abs_of_pos hn]
    rw [show -(1:ℝ)/2 = -(1/2) by ring, Real.rpow_neg (mul_nonneg (Nat.cast_nonneg n) (hpos n).le),
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (div_le_iff₀' hn)
  let dx (n : ℕ) (ω : Ω n) := s n * (X n ω - x)
  let dy (n : ℕ) (ω : Ω n) := s n * (Y n ω - y)
  obtain ⟨C,hC,hbias⟩ := bandwidth_bound h hpos hO
  have bd (F W r : ∀ n, Ω n → ℝ) (v b : ℝ)
      (hF : ∀ n ω, F n ω = v+b*h n^2+W n ω/s n+r n ω)
      (hW : BoundedProb μ W) (hr' : ConvInProb μ (fun n ω => s n * r n ω) 0) :
      BoundedProb μ (fun n ω => s n * (F n ω - v)) := by
    have hdet : BoundedProb μ (fun n _ => b * (s n * h n^2)) := by
      intro δ _
      refine ⟨|b| * C + 1, by positivity, ?_⟩
      filter_upwards [hbias,hs0] with n hn hn0
      have hle : |b * (s n * h n^2)| ≤ |b| * C := by
        rw [abs_mul,abs_of_nonneg (mul_nonneg hn0.le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
      simp only [show ¬ |b| * C + 1 < |b * (s n * h n ^ 2)| by linarith, Set.setOf_false, measure_empty, zero_le]
    apply bounded_eq _ (bounded_add (bounded_add hdet hW) (bounded_of_cip hr'))
    filter_upwards [hs0] with n hn
    funext ω
    rw [hF]
    field_simp
    ring
  have hU := hUV.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 2) => v 0) (by fun_prop)
  have hV := hUV.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin 2) => v 1) (by fun_prop)
  have hdx : BoundedProb μ dx := bd X U rx x bx hX (bounded_law hU) (hr hrx)
  have hdy : BoundedProb μ dy := bd Y V ry y byy hY (bounded_law hV) (hr hry)
  have hinv : ConvInProb μ (fun n _ => (s n)⁻¹) 0 := by
    intro ε hε
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [(tendsto_inv_atTop_zero.comp hsTop).eventually_lt_const hε, hs0] with n hn hn0
    change 0 = μ n {ω | ε ≤ |(s n)⁻¹ - 0|}
    change (s n)⁻¹ < ε at hn
    simp only [sub_zero, abs_of_pos (inv_pos.2 hn0), not_le.mpr hn, Set.setOf_false, measure_empty]
  have hYlim : ConvInProb μ Y y := by
    intro ε hε
    refine (cip_tight_mul hdy hinv ε hε).congr' ?_
    filter_upwards [hs0] with n hn
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq,dy,sub_zero, mul_right_comm (s n) _ (s n)⁻¹, mul_inv_cancel₀ hn.ne',one_mul]
  have hi : ConvInProb μ (fun n ω => (Y n ω)⁻¹-y⁻¹) 0 := by
    have := Delta.cip_map (ι := Unit) (fun _ => Y) (fun _ => y) (fun _ => hYlim)
      (fun v => (v ())⁻¹-y⁻¹) (((continuous_apply ()).continuousAt.inv₀ hy).sub continuousAt_const)
    simpa using this
  have hproj := hUV.continuous_comp
    (g := fun v : EuclideanSpace ℝ (Fin 2) => y⁻¹ * v 0 + (-(x/y^2)) * v 1) (by fun_prop)
  let linear (n : ℕ) (ω : Ω n) := y⁻¹ * U n ω + (-(x/y^2)) * V n ω
  let var := 1 / y ^ 2 * (S 0 0 + x ^ 2 / y ^ 2 * S 1 1 - 2 * x / y * S 0 1)
  have hlin : ConvInDistNormal μ linear var := by
    refine ⟨hproj.forall_aemeasurable, (by fun_prop), ?_⟩
    convert hproj.tendsto using 2
    congr 1
    apply Subtype.ext
    change (normal0 var).map (fun x => x) = _
    rw [Measure.map_id']
    change _ = (multivariateGaussian 0 S).map (fun v => y⁻¹ * v 0 + (-(x/y^2)) * v 1)
    rw [gaussianContrast _ _ _ hS]
    congr 1
    dsimp [var]
    ring
  let actual (n : ℕ) (ω : Ω n) := s n * (X n ω / Y n ω - x/y - h n^2*(bx/y-x*byy/y^2))
  apply transfer (X := linear) (Y := actual) hlin _ (fun n => by dsimp [actual]; fun_prop)
  have h1 := cip_tight_mul hdx hi
  have h2 := Delta.cip_const_mul (-(x/y)) (cip_tight_mul hdy hi)
  have h3 := Delta.cip_const_mul y⁻¹ (hr hrx)
  have h4 := Delta.cip_const_mul (-(x/y^2)) (hr hry)
  have hf := Delta.cip_add (Delta.cip_add h1 h2) (Delta.cip_add h3 h4)
  simp only [mul_zero,add_zero] at hf
  have hbad : Tendsto (fun n => μ n {ω | Y n ω = 0}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hYlim |y| (abs_pos.2 hy))
      (fun _ => bot_le)
    intro n
    exact measure_mono fun ω hω => by simp [show Y n ω = 0 from hω]
  have hh := Delta.cip_congr (X := fun n ω => actual n ω-linear n ω) hf (by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hs0] with n hn
    apply measure_mono
    intro ω hω
    by_contra hnY
    apply hω
    dsimp [actual,linear,dx,dy]
    change Y n ω ≠ 0 at hnY
    have ex : s n * rx n ω = s n * (X n ω - x - bx*h n^2) - U n ω := by
      rw [hX]; change s n * rx n ω = s n * (x + bx*h n^2 + U n ω/s n + rx n ω - x - bx*h n^2) - U n ω; field_simp [hn.ne']; ring
    have ey : s n * ry n ω = s n * (Y n ω - y - byy*h n^2) - V n ω := by
      rw [hY]; change s n * ry n ω = s n * (y + byy*h n^2 + V n ω/s n + ry n ω - y - byy*h n^2) - V n ω; field_simp [hn.ne']; ring
    rw [ex,ey]
    field_simp [hy,hnY]
    ring)
  simpa only [ConvInProb, Real.norm_eq_abs,sub_zero] using hh
