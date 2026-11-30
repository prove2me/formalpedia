-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.theorem_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:12:38.207134+00:00
-- url     : https://prove2.me/submissions/1f6e51bb-2bb5-4570-90ae-f67016931637

import Mathlib

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace OPIP6

noncomputable def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
noncomputable def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem phi_eq (x : ℝ) : phi x = Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi) := by
  unfold phi
  rw [gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  ring

theorem phi_pos (x : ℝ) : 0 < phi x := by
  rw [phi_eq]; positivity

lemma sqrt2pi_ge : 2 ≤ Real.sqrt (2 * Real.pi) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  calc (2:ℝ) = Real.sqrt 4 := h4.symm
    _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])

theorem phi_le (x : ℝ) : phi x ≤ 1 / 2 := by
  rw [phi_eq, div_le_div_iff₀ (by linarith [sqrt2pi_ge]) (by norm_num)]
  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  nlinarith [sqrt2pi_ge]

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by
  rw [phi_eq, phi_eq, neg_sq]

lemma hd_gauss (x : ℝ) : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
  exact ((hasDerivAt_pow 2 x).fun_neg.div_const 2).congr_deriv (by push_cast; ring)

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  have hf : phi = fun y => Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi) := funext phi_eq
  have h := ((hd_gauss x).exp).div_const (Real.sqrt (2 * Real.pi))
  have h2 : HasDerivAt (fun y => Real.exp (-y ^ 2 / 2) / Real.sqrt (2 * Real.pi)) (-x * phi x) x :=
    h.congr_deriv (by rw [phi_eq]; ring)
  rwa [← hf] at h2

lemma continuous_phi : Continuous phi :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_phi x).continuousAt

lemma phi_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : phi b ≤ phi a := by
  rw [phi_eq, phi_eq]
  gcongr

lemma Phi_eq_integral (y : ℝ) : Phi y = ∫ t in Set.Iic y, phi t := by
  unfold Phi phi
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic (fun t _ => gaussianPDFReal_nonneg _ _ _)

lemma Phi_sub (a y : ℝ) : Phi y - Phi a = ∫ t in a..y, phi t := by
  rw [Phi_eq_integral, Phi_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic (integrable_gaussianPDFReal 0 1).integrableOn
    (integrable_gaussianPDFReal 0 1).integrableOn

theorem hasDerivAt_Phi (x : ℝ) : HasDerivAt Phi (phi x) x := by
  have h : Phi = fun y => Phi 0 + ∫ t in (0:ℝ)..y, phi t := by
    funext y; rw [← Phi_sub 0 y]; ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_phi.intervalIntegrable _ _)
    continuous_phi.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_phi.continuousAt).const_add _

lemma Phi_strictMono : StrictMono Phi :=
  strictMono_of_hasDerivAt_pos hasDerivAt_Phi phi_pos

theorem Phi_pos (x : ℝ) : 0 < Phi x :=
  lt_of_le_of_lt (cdf_nonneg _ _) (Phi_strictMono (by linarith : x - 1 < x))

theorem Phi_mono : Monotone Phi := monotone_cdf _

lemma Phi_atTop : Tendsto Phi atTop (𝓝 1) := tendsto_cdf_atTop _
lemma Phi_atBot : Tendsto Phi atBot (𝓝 0) := tendsto_cdf_atBot _

theorem Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  set g : ℝ → ℝ := fun y => Phi (-y) + Phi y with hg
  have hd : ∀ y, HasDerivAt g (phi (-y) * (-1) + phi y) y := fun y =>
    ((hasDerivAt_Phi (-y)).comp y (hasDerivAt_neg y)).add (hasDerivAt_Phi y)
  have hconst : ∀ y z, g y = g z := by
    apply is_const_of_deriv_eq_zero
    · exact fun y => (hd y).differentiableAt
    · intro y; rw [(hd y).deriv, phi_neg]; ring
  have hlim : Tendsto g atTop (𝓝 (0 + 1)) :=
    (Phi_atBot.comp tendsto_neg_atTop_atBot).add Phi_atTop
  have hc : g = fun _ => g x := funext fun y => hconst y x
  rw [hc] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  simp only [hg] at this
  linarith

theorem Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0
  rw [neg_zero] at this
  linarith

lemma tendsto_gauss0 : Tendsto (fun t : ℝ => Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul (Real.exp (1 / 2))
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_ge_atTop 0] with t ht; positivity
  · filter_upwards [eventually_ge_atTop 0] with t ht
    have : Real.exp (-t ^ 2 / 2) ≤ Real.exp (1 / 2) * Real.exp (-t) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (t - 1)]
    simpa using this

lemma phi_tendsto : Tendsto phi atTop (𝓝 0) := by
  have h := tendsto_gauss0.div_const (Real.sqrt (2 * Real.pi))
  rw [zero_div] at h
  refine h.congr fun t => ?_
  rw [phi_eq]

lemma tail_tendsto : Tendsto (fun t => 1 - Phi t) atTop (𝓝 0) := by
  have := (tendsto_const_nhds (x := (1:ℝ))).sub Phi_atTop
  rwa [sub_self] at this

lemma nonneg_of_deriv_nonpos' {g g' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x, a ≤ x → HasDerivAt g (g' x) x)
    (hneg : ∀ x, a ≤ x → g' x ≤ 0) (hlim : Tendsto g atTop (𝓝 0)) :
    ∀ x, a ≤ x → 0 ≤ g x := by
  intro x hx
  have hanti : AntitoneOn g (Set.Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hd y (le_of_lt hy)).deriv]
      exact hneg y (le_of_lt hy)
  apply le_of_tendsto hlim
  rw [eventually_atTop]
  exact ⟨x, fun y hy => hanti hx (le_trans hx hy) hy⟩

/-- Mills-ratio bound `ϕ(y) ≤ (y+1)(1-Φ(y))`, `y ≥ 0` (CCK, proof of Lemma 2, eq. (3)). -/
lemma mills (y : ℝ) (hy : 0 ≤ y) : phi y ≤ (y + 1) * (1 - Phi y) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun t => (1 - Phi t) - phi t / (t + 1))
      (-(t * phi t) / (t + 1) ^ 2) t := by
    intro t ht
    have h1 := (hasDerivAt_Phi t).const_sub 1
    have h2 := (hasDerivAt_phi t).div ((hasDerivAt_id' t).add_const 1) (by linarith : t + 1 ≠ 0)
    refine (h1.sub h2).congr_deriv ?_
    have : t + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hlim : Tendsto (fun t => (1 - Phi t) - phi t / (t + 1)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => phi t / (t + 1)) atTop (𝓝 0) :=
      phi_tendsto.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_id)
    have := tail_tendsto.sub h2
    rwa [sub_zero] at this
  have key := nonneg_of_deriv_nonpos' hd (fun t ht => by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have := phi_pos t; nlinarith) hlim y hy
  have h1 : 0 < y + 1 := by linarith
  have key' : 0 ≤ (1 - Phi y) - phi y / (y + 1) := key
  have : phi y / (y + 1) ≤ 1 - Phi y := by linarith
  rw [div_le_iff₀ h1] at this
  linarith

lemma key_hazard (Λ s : ℝ) (hΛ : 0 ≤ Λ) (hs : -Λ < s) : phi s ≤ (Λ + 1) * Phi s := by
  rcases le_or_gt 0 s with h | h
  · have h1 : 1 / 2 ≤ Phi s := by rw [← Phi_zero]; exact Phi_mono h
    have h2 := phi_le s
    nlinarith [Phi_pos s]
  · have hm := mills (-s) (by linarith)
    rw [phi_neg, Phi_neg] at hm
    have : 0 < Phi s := Phi_pos s
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Λ + s) this.le]

lemma key_far (Λ s : ℝ) (hΛ : 0 ≤ Λ) (hs : s ≤ -Λ) : phi s ≤ phi Λ := by
  rw [← phi_neg s]; exact phi_anti hΛ (by linarith)

/-- One-dimensional core (Nazarov / CCK Lemma 2 in a slab form). -/
lemma core {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν]
    (W : ℝ → Set β) (hW : ∀ s t, s ≤ t → W t ⊆ W s) (a δ Λ : ℝ) (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ)
    (hA : MeasurableSet {p : ℝ × β | a ≤ p.1 ∧ p.1 < a + δ ∧ p.2 ∈ W p.1})
    (hN : MeasurableSet {p : ℝ × β | p.1 < a + δ ∧ p.2 ∈ W p.1}) :
    ((gaussianReal 0 1).prod ν) {p | a ≤ p.1 ∧ p.1 < a + δ ∧ p.2 ∈ W p.1} ≤
      ENNReal.ofReal (δ * (phi Λ + (Λ + 1) *
        (((gaussianReal 0 1).prod ν) {p | p.1 < a + δ ∧ p.2 ∈ W p.1}).toReal)) := by
  set A := {p : ℝ × β | a ≤ p.1 ∧ p.1 < a + δ ∧ p.2 ∈ W p.1} with hAdef
  set N := {p : ℝ × β | p.1 < a + δ ∧ p.2 ∈ W p.1} with hNdef
  set q := (((gaussianReal 0 1).prod ν) N).toReal with hq
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  set K := phi Λ + (Λ + 1) * q with hK
  have hK0 : 0 ≤ K := by have := phi_pos Λ; positivity
  have hNfin : ((gaussianReal 0 1).prod ν) N ≠ ∞ := measure_ne_top _ _
  have step : ∀ s, s < a + δ →
      ν (W s) * ENNReal.ofReal (Phi s) ≤ ((gaussianReal 0 1).prod ν) N := by
    intro s hs
    rw [Measure.prod_apply hN]
    unfold Phi
    rw [ofReal_cdf, ← lintegral_indicator_const measurableSet_Iic]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ Set.Iic s
    · rw [Set.indicator_of_mem ht]
      apply measure_mono
      intro r hr
      exact ⟨lt_of_le_of_lt ht hs, hW t s ht hr⟩
    · simp [ht]
  rw [Measure.prod_apply hA]
  have hmeasf : Measurable fun s => ν (Prod.mk s ⁻¹' A) := measurable_measure_prodMk_left hA
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeasf]
  calc ∫⁻ s, (gaussianPDF 0 1 * fun s => ν (Prod.mk s ⁻¹' A)) s
      ≤ ∫⁻ s, (Set.Ico a (a + δ)).indicator (fun _ => ENNReal.ofReal K) s := by
        apply lintegral_mono
        intro s
        simp only [Pi.mul_apply]
        by_cases hs : s ∈ Set.Ico a (a + δ)
        · rw [Set.indicator_of_mem hs]
          have hsec : Prod.mk s ⁻¹' A = W s := by
            ext r; simp [A, hs.1, hs.2]
          rw [hsec]
          have hst := step s hs.2
          set x := (ν (W s)).toReal with hx
          have hνx : ν (W s) = ENNReal.ofReal x := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
          have hx1 : x ≤ 1 :=
            ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := ν) (s := W s))
          rw [hνx, ← ENNReal.ofReal_toReal hNfin, ← ENNReal.ofReal_mul hx0,
            ENNReal.ofReal_le_ofReal_iff hq0] at hst
          have hPhi := Phi_pos s
          rw [gaussianPDF, hνx, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
          apply ENNReal.ofReal_le_ofReal
          change phi s * x ≤ K
          rcases le_or_gt s (-Λ) with h | h
          · have h1 := key_far Λ s hΛ h
            have h2 := phi_pos s
            have : phi s * x ≤ phi s := by nlinarith
            nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Λ + 1) hq0]
          · have h1 := key_hazard Λ s hΛ h
            have : phi s * x ≤ (Λ + 1) * Phi s * x := mul_le_mul_of_nonneg_right h1 hx0
            have : (Λ + 1) * Phi s * x ≤ (Λ + 1) * q := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            nlinarith [phi_pos Λ]
        · have hsec : Prod.mk s ⁻¹' A = ∅ := by
            ext r; simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false]
            intro h; exact hs ⟨h.1, h.2.1⟩
          rw [hsec]; simp
    _ = ENNReal.ofReal K * volume (Set.Ico a (a + δ)) :=
        lintegral_indicator_const measurableSet_Ico _
    _ = ENNReal.ofReal (δ * K) := by
        rw [Real.volume_Ico, ← ENNReal.ofReal_mul hK0]; congr 1; ring

section Main
variable {m : ℕ}

noncomputable def mean (Q : Measure (Fin m → ℝ)) (k : Fin m) : ℝ := ∫ x, x k ∂Q
noncomputable def sd (Q : Measure (Fin m → ℝ)) (k : Fin m) : ℝ :=
  Real.sqrt (Var[fun x : Fin m → ℝ => x k; Q])
noncomputable def S (Q : Measure (Fin m → ℝ)) (k : Fin m) (x : Fin m → ℝ) : ℝ :=
  (sd Q k)⁻¹ * (x k - mean Q k)
noncomputable def rho (Q : Measure (Fin m → ℝ)) (j k : Fin m) : ℝ := cov[S Q k, S Q j; Q]
def Wset (ρ a : Fin m → ℝ) (j : Fin m) (s : ℝ) : Set (Fin m → ℝ) :=
  {r | ∀ k, (k < j → s - a j < ρ k * s + r k - a k) ∧ s - a j ≤ ρ k * s + r k - a k}

lemma measurable_S (Q : Measure (Fin m → ℝ)) (k : Fin m) : Measurable (S Q k) := by
  unfold S; fun_prop

lemma meas_W (ρ a : Fin m → ℝ) (j : Fin m) :
    MeasurableSet {p : ℝ × (Fin m → ℝ) | p.2 ∈ Wset ρ a j p.1} := by
  have : {p : ℝ × (Fin m → ℝ) | p.2 ∈ Wset ρ a j p.1} = ⋂ k,
      ({p : ℝ × (Fin m → ℝ) | k < j → p.1 - a j < ρ k * p.1 + p.2 k - a k} ∩
        {p | p.1 - a j ≤ ρ k * p.1 + p.2 k - a k}) := by
    ext p; simp [Wset, Set.mem_iInter]
  rw [this]
  refine MeasurableSet.iInter fun k => MeasurableSet.inter ?_
    (measurableSet_le (by fun_prop) (by fun_prop))
  by_cases hk : k < j
  · simp only [hk, true_implies]; exact measurableSet_lt (by fun_prop) (by fun_prop)
  · simp only [hk, false_implies, Set.ofPred_true]; exact MeasurableSet.univ

lemma Wset_anti (ρ a : Fin m → ℝ) (hρ : ∀ k, ρ k ≤ 1) (j : Fin m) :
    ∀ s t, s ≤ t → Wset ρ a j t ⊆ Wset ρ a j s := by
  intro s t hst r hr k
  obtain ⟨h1, h2⟩ := hr k
  have : (1 - ρ k) * s ≤ (1 - ρ k) * t := mul_le_mul_of_nonneg_left hst (by linarith [hρ k])
  exact ⟨fun hk => by have := h1 hk; nlinarith, by nlinarith⟩

variable (Q : Measure (Fin m → ℝ)) [IsGaussian Q]

lemma hgl_coord (k : Fin m) : HasGaussianLaw (fun x : Fin m → ℝ => x k) Q := by
  have : IsGaussian (Q.map (ContinuousLinearMap.proj k : (Fin m → ℝ) →L[ℝ] ℝ)) := inferInstance
  exact ⟨this⟩

lemma memLp_S (k : Fin m) : MemLp (S Q k) 2 Q := by
  have h := (hgl_coord Q k).memLp_two
  exact (h.sub (memLp_const (mean Q k))).const_mul _

lemma var_S (b₀ : ℝ) (hb₀ : 0 < b₀) (hvar : ∀ j, b₀ ≤ Var[fun x : Fin m → ℝ => x j; Q])
    (k : Fin m) : Var[S Q k; Q] = 1 := by
  have hv : 0 < Var[fun x : Fin m → ℝ => x k; Q] := lt_of_lt_of_le hb₀ (hvar k)
  have e : S Q k = fun x => (sd Q k)⁻¹ * ((fun y : Fin m → ℝ => y k - mean Q k) x) := rfl
  rw [e, variance_const_mul, variance_sub_const (measurable_pi_apply k).aestronglyMeasurable]
  unfold sd
  rw [inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']

lemma mean_S (k : Fin m) : ∫ x, S Q k x ∂Q = 0 := by
  have hi : Integrable (fun x : Fin m → ℝ => x k) Q := (hgl_coord Q k).integrable
  unfold S
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const]
  simp [mean]

lemma rho_le (b₀ : ℝ) (hb₀ : 0 < b₀) (hvar : ∀ j, b₀ ≤ Var[fun x : Fin m → ℝ => x j; Q])
    (j k : Fin m) : rho Q j k ≤ 1 := by
  have h := variance_fun_sub (memLp_S Q k) (memLp_S Q j)
  rw [var_S Q b₀ hb₀ hvar, var_S Q b₀ hb₀ hvar] at h
  have := variance_nonneg (fun x => S Q k x - S Q j x) Q
  unfold rho; linarith

/-- the linear part of the joint map. -/
noncomputable def Lmap (j : Fin m) : (Fin m → ℝ) →ₗ[ℝ] (Unit → ℝ) × (Fin m → ℝ) where
  toFun x := (fun _ => (sd Q j)⁻¹ * x j,
    fun k => (sd Q k)⁻¹ * x k - rho Q j k * ((sd Q j)⁻¹ * x j))
  map_add' x y := by
    ext
    · simp; ring
    · simp; ring
  map_smul' c x := by
    ext
    · simp; ring
    · simp; ring

lemma hgl_joint (j : Fin m) :
    HasGaussianLaw (fun x : Fin m → ℝ =>
      ((fun _ : Unit => S Q j x), fun k => S Q k x - rho Q j k * S Q j x)) Q := by
  set L : (Fin m → ℝ) →L[ℝ] (Unit → ℝ) × (Fin m → ℝ) := LinearMap.toContinuousLinearMap (Lmap Q j)
  set c : (Unit → ℝ) × (Fin m → ℝ) := ((fun _ => -((sd Q j)⁻¹ * mean Q j)),
    fun k => -((sd Q k)⁻¹ * mean Q k) + rho Q j k * ((sd Q j)⁻¹ * mean Q j))
  have hf : (fun x : Fin m → ℝ =>
      ((fun _ : Unit => S Q j x), fun k => S Q k x - rho Q j k * S Q j x)) =
      (fun y => y + c) ∘ L := by
    funext x
    ext
    · simp [L, c, Lmap, S]; ring
    · simp [L, c, Lmap, S]; ring
  rw [hf]
  have : IsGaussian (Q.map ((fun y => y + c) ∘ L)) := by
    rw [← Measure.map_map (measurable_add_const c) L.measurable]
    infer_instance
  exact IsGaussian.hasGaussianLaw

lemma law_S (b₀ : ℝ) (hb₀ : 0 < b₀) (hvar : ∀ j, b₀ ≤ Var[fun x : Fin m → ℝ => x j; Q])
    (j : Fin m) : Q.map (S Q j) = gaussianReal 0 1 := by
  have h : HasGaussianLaw (S Q j) Q := (hgl_joint Q j).fst.eval ()
  rw [h.map_eq_gaussianReal, mean_S, var_S Q b₀ hb₀ hvar]
  simp

lemma joint_law (b₀ : ℝ) (hb₀ : 0 < b₀) (hvar : ∀ j, b₀ ≤ Var[fun x : Fin m → ℝ => x j; Q])
    (j : Fin m) :
    Q.map (fun x => (S Q j x, fun k => S Q k x - rho Q j k * S Q j x)) =
      (gaussianReal 0 1).prod (Q.map (fun x k => S Q k x - rho Q j k * S Q j x)) := by
  have hcov : ∀ (i : Unit) (k : Fin m),
      cov[(fun _ : Unit => S Q j) i, (fun k x => S Q k x - rho Q j k * S Q j x) k; Q] = 0 := by
    intro i k
    simp only
    rw [covariance_fun_sub_right (memLp_S Q j) (memLp_S Q k) ((memLp_S Q j).const_mul _),
      covariance_const_mul_right, covariance_self (measurable_S Q j).aemeasurable,
      var_S Q b₀ hb₀ hvar, covariance_comm]
    unfold rho; ring
  have hind := (hgl_joint Q j).indepFun_of_covariance_eval
    (X := fun _ : Unit => S Q j) (Y := fun k x => S Q k x - rho Q j k * S Q j x) hcov
  have h2 : IndepFun (S Q j) (fun x k => S Q k x - rho Q j k * S Q j x) Q :=
    hind.comp (measurable_pi_apply ()) measurable_id
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_S Q j).aemeasurable
    (measurable_pi_lambda _ fun k => (measurable_S Q k).sub
      ((measurable_S Q j).const_mul _)).aemeasurable).1 h2
  rw [law_S Q b₀ hb₀ hvar] at h3
  exact h3

lemma main (hm : 0 < m) (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hvar : ∀ j, b₀ ≤ Var[fun x : Fin m → ℝ => x j; Q]) (u : Fin m → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    Q (Set.Ici u \ Set.Ici (fun j => u j + δ)) ≤
      ENNReal.ofReal ((δ / Real.sqrt b₀) * (Real.sqrt (2 * Real.log m) + 2)) := by
  set δ' := δ / Real.sqrt b₀ with hδ'
  have hsb : 0 < Real.sqrt b₀ := Real.sqrt_pos.2 hb₀
  have hδ'0 : 0 ≤ δ' := by positivity
  set Λ := Real.sqrt (2 * Real.log m) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  set a : Fin m → ℝ := fun k => (sd Q k)⁻¹ * (u k - mean Q k) with ha
  have hsd : ∀ k, Real.sqrt b₀ ≤ sd Q k := fun k => Real.sqrt_le_sqrt (hvar k)
  have hsdpos : ∀ k, 0 < sd Q k := fun k => lt_of_lt_of_le hsb (hsd k)
  let Ψ : Fin m → (Fin m → ℝ) → ℝ × (Fin m → ℝ) :=
    fun j x => (S Q j x, fun k => S Q k x - rho Q j k * S Q j x)
  have hΨm : ∀ j, Measurable (Ψ j) := fun j =>
    (measurable_S Q j).prodMk (measurable_pi_lambda _ fun k =>
      (measurable_S Q k).sub ((measurable_S Q j).const_mul _))
  let A : Fin m → Set (ℝ × (Fin m → ℝ)) :=
    fun j => {p | a j ≤ p.1 ∧ p.1 < a j + δ' ∧ p.2 ∈ Wset (rho Q j) a j p.1}
  let N : Fin m → Set (ℝ × (Fin m → ℝ)) :=
    fun j => {p | p.1 < a j + δ' ∧ p.2 ∈ Wset (rho Q j) a j p.1}
  have hAm : ∀ j, MeasurableSet (A j) := fun j =>
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter (meas_W _ a j))
  have hNm : ∀ j, MeasurableSet (N j) := fun j =>
    (measurableSet_lt measurable_fst measurable_const).inter (meas_W _ a j)
  have hper : ∀ j, Q (Ψ j ⁻¹' A j) ≤
      ENNReal.ofReal (δ' * (phi Λ + (Λ + 1) * (Q (Ψ j ⁻¹' N j)).toReal)) := by
    intro j
    rw [← Measure.map_apply (hΨm j) (hAm j), ← Measure.map_apply (hΨm j) (hNm j)]
    have hJ : Q.map (Ψ j) = (gaussianReal 0 1).prod
        (Q.map (fun x k => S Q k x - rho Q j k * S Q j x)) := joint_law Q b₀ hb₀ hvar j
    rw [hJ]
    haveI : IsProbabilityMeasure (Q.map (fun x k => S Q k x - rho Q j k * S Q j x)) :=
      Measure.isProbabilityMeasure_map (measurable_pi_lambda _ fun k =>
        (measurable_S Q k).sub ((measurable_S Q j).const_mul _)).aemeasurable
    exact core _ (Wset (rho Q j) a j) (Wset_anti _ a (rho_le Q b₀ hb₀ hvar j) j) (a j) δ' Λ
      hδ'0 hΛ0 (hAm j) (hNm j)
  have hcover : Set.Ici u \ Set.Ici (fun j => u j + δ) ⊆ ⋃ j, Ψ j ⁻¹' A j := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    simp only [Set.mem_Ici] at hx1 hx2
    have hle : ∀ k, u k ≤ x k := fun k => hx1 k
    have hex : ∃ k0, x k0 < u k0 + δ := by
      by_contra hcon
      push Not at hcon
      exact hx2 (fun k => hcon k)
    obtain ⟨k0, hk0⟩ := hex
    set T : Fin m → ℝ := fun k => S Q k x - a k with hT
    have hTe : ∀ k, T k = (sd Q k)⁻¹ * (x k - u k) := by
      intro k; simp only [hT, S, ha]; ring
    have hT0 : ∀ k, 0 ≤ T k := fun k => by
      rw [hTe]; exact mul_nonneg (inv_nonneg.2 (hsdpos k).le) (by linarith [hle k])
    have hTk0 : T k0 < δ' := by
      rw [hTe]
      have h1 : (sd Q k0)⁻¹ * (x k0 - u k0) < (sd Q k0)⁻¹ * δ :=
        mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 (hsdpos k0))
      have h2 : (sd Q k0)⁻¹ * δ ≤ δ' := by
        rw [hδ', inv_mul_eq_div]; exact div_le_div_of_nonneg_left hδ.le hsb (hsd k0)
      linarith
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ T Finset.univ_nonempty
    set F := Finset.univ.filter (fun k => T k = T j0) with hF
    have hFne : F.Nonempty := ⟨j0, by simp [hF]⟩
    set j := F.min' hFne with hj
    have hjF : j ∈ F := Finset.min'_mem F hFne
    have hTj : T j = T j0 := by simpa [hF] using hjF
    have hmin : ∀ k, T j ≤ T k := fun k => by rw [hTj]; exact hj0 k (Finset.mem_univ k)
    have hstrict : ∀ k, k < j → T j < T k := by
      intro k hk
      rcases lt_or_eq_of_le (hmin k) with h | h
      · exact h
      · exfalso
        have hkF : k ∈ F := by
          simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]; rw [← hTj]; exact h.symm
        have := Finset.min'_le F k hkF
        rw [← hj] at this
        exact absurd hk (not_lt.2 this)
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    have e : ∀ k, rho Q j k * S Q j x + (S Q k x - rho Q j k * S Q j x) - a k = T k := by
      intro k; simp only [hT]; ring
    have hTjdef : S Q j x - a j = T j := rfl
    show a j ≤ S Q j x ∧ S Q j x < a j + δ' ∧ ∀ k, (k < j → S Q j x - a j <
      rho Q j k * S Q j x + (S Q k x - rho Q j k * S Q j x) - a k) ∧
      S Q j x - a j ≤ rho Q j k * S Q j x + (S Q k x - rho Q j k * S Q j x) - a k
    refine ⟨by linarith [hT0 j], by linarith [hmin k0], fun k => ⟨fun hk => ?_, ?_⟩⟩
    · rw [e k, hTjdef]; exact hstrict k hk
    · rw [e k, hTjdef]; exact hmin k
  have hdisj : Pairwise (Function.onFun Disjoint fun j => Ψ j ⁻¹' N j) := by
    intro j j' hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    have c1 : ∀ k, (k < j → S Q j x - a j <
        rho Q j k * S Q j x + (S Q k x - rho Q j k * S Q j x) - a k) ∧
        S Q j x - a j ≤ rho Q j k * S Q j x + (S Q k x - rho Q j k * S Q j x) - a k := h1.2
    have c2 : ∀ k, (k < j' → S Q j' x - a j' <
        rho Q j' k * S Q j' x + (S Q k x - rho Q j' k * S Q j' x) - a k) ∧
        S Q j' x - a j' ≤ rho Q j' k * S Q j' x + (S Q k x - rho Q j' k * S Q j' x) - a k := h2.2
    rcases lt_or_gt_of_ne hne with h | h
    · have h3 := (c2 j).1 h
      have h4 := (c1 j').2
      linarith
    · have h3 := (c1 j').1 h
      have h4 := (c2 j).2
      linarith
  have hsumN : ∑ j, (Q (Ψ j ⁻¹' N j)).toReal ≤ 1 := by
    rw [← ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
    have : ∑ j, Q (Ψ j ⁻¹' N j) = Q (⋃ j, Ψ j ⁻¹' N j) := by
      rw [measure_iUnion hdisj (fun j => hΨm j (hNm j)), tsum_fintype]
    rw [this]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hmphi : (m : ℝ) * phi Λ ≤ 1 := by
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
    rw [phi_eq, hΛ, Real.sq_sqrt (by linarith)]
    have : Real.exp (-(2 * Real.log m) / 2) = (m:ℝ)⁻¹ := by
      rw [show -(2 * Real.log m) / 2 = -Real.log m by ring, Real.exp_neg,
        Real.exp_log (by linarith)]
    rw [this, mul_div_assoc', mul_inv_cancel₀ (by linarith),
      div_le_one (by linarith [sqrt2pi_ge])]
    linarith [sqrt2pi_ge]
  calc Q (Set.Ici u \ Set.Ici (fun j => u j + δ)) ≤ Q (⋃ j, Ψ j ⁻¹' A j) := measure_mono hcover
    _ ≤ ∑ j, Q (Ψ j ⁻¹' A j) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ j, ENNReal.ofReal (δ' * (phi Λ + (Λ + 1) * (Q (Ψ j ⁻¹' N j)).toReal)) :=
        Finset.sum_le_sum fun j _ => hper j
    _ = ENNReal.ofReal (∑ j, δ' * (phi Λ + (Λ + 1) * (Q (Ψ j ⁻¹' N j)).toReal)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j _
        have := phi_pos Λ
        positivity
    _ ≤ ENNReal.ofReal (δ' * (Λ + 2)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_left _ hδ'0
        have := mul_le_mul_of_nonneg_left hsumN (by linarith : (0:ℝ) ≤ Λ + 1)
        linarith

end Main

end OPIP6

open OPIP6 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : ℕ) (hm : 0 < m)
    (Z : Ω → Fin m → ℝ) (hZ : HasGaussianLaw Z P)
    (b₀ : ℝ) (hb₀ : 0 < b₀)
    (hvar : ∀ j : Fin m, b₀ ≤ variance (fun ω => Z ω j) P)
    (u : Fin m → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    P.real {ω | Z ω ∈ Set.Ici u \ Set.Ici (fun j => u j + δ)} ≤
      (δ / Real.sqrt b₀) * (Real.sqrt (2 * Real.log m) + 2) := by
  haveI := hZ.isGaussian_map
  have hvar' : ∀ j, b₀ ≤ Var[fun x : Fin m → ℝ => x j; P.map Z] := by
    intro j
    rw [variance_map (measurable_pi_apply j).aemeasurable hZ.aemeasurable]
    exact hvar j
  have hmeas : MeasurableSet (Set.Ici u \ Set.Ici (fun j => u j + δ)) :=
    measurableSet_Ici.diff measurableSet_Ici
  have key := OPIP6.main (P.map Z) hm b₀ hb₀ hvar' u δ hδ
  rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable hmeas] at key
  have hb : 0 ≤ (δ / Real.sqrt b₀) * (Real.sqrt (2 * Real.log m) + 2) := by positivity
  exact ENNReal.toReal_le_of_le_ofReal hb key
