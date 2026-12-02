-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_init_clamp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:08:28.128868+00:00
-- url     : https://prove2.me/submissions/04f216cb-fa78-4aec-b9af-fb52a5911b9c

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.InitD

open PowerOfDUniversality.Diffusion

variable {k : ℕ}

/-- The law of `Z j` (with a dummy value when it is not defined). -/
noncomputable def lawM (ν : Measure (Fin k → ℝ))
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (Z : ∀ j, Ω j → Fin k → ℝ) (j : ℕ) : Measure (Fin k → ℝ) :=
  open Classical in
  if IsProbabilityMeasure (P j) ∧ AEMeasurable (Z j) (P j) then (P j).map (Z j) else ν

lemma lawM_prob (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (Z : ∀ j, Ω j → Fin k → ℝ) (j : ℕ) : IsProbabilityMeasure (lawM ν P Z j) := by
  unfold lawM
  split_ifs with h
  · have := h.1; exact Measure.isProbabilityMeasure_map h.2
  · infer_instance

/-- The law of `Z j` as a probability measure. -/
noncomputable def lawPM (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (Z : ∀ j, Ω j → Fin k → ℝ) (j : ℕ) : ProbabilityMeasure (Fin k → ℝ) :=
  ⟨lawM ν P Z j, lawM_prob ν P Z j⟩

lemma lawPM_integral (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (Z : ∀ j, Ω j → Fin k → ℝ) (j : ℕ)
    (h : IsProbabilityMeasure (P j) ∧ AEMeasurable (Z j) (P j))
    (f : (Fin k → ℝ) → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂(lawPM ν P Z j : Measure (Fin k → ℝ)) = ∫ ω, f (Z j ω) ∂(P j) := by
  unfold lawPM
  rw [ProbabilityMeasure.coe_mk]
  unfold lawM
  rw [if_pos h]
  exact integral_map h.2 hf.aestronglyMeasurable

lemma tendsto_lawPM_iff (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (Z : ∀ j, Ω j → Fin k → ℝ)
    (h : ∀ᶠ j in atTop, IsProbabilityMeasure (P j) ∧ AEMeasurable (Z j) (P j))
    (f : (Fin k → ℝ) → ℝ) (hf : Continuous f) (L : ℝ) :
    Tendsto (fun j => ∫ x, f x ∂(lawPM ν P Z j : Measure (Fin k → ℝ))) atTop (𝓝 L) ↔
      Tendsto (fun j => ∫ ω, f (Z j ω) ∂(P j)) atTop (𝓝 L) := by
  apply tendsto_congr'
  filter_upwards [h] with j hj
  exact lawPM_integral ν P Z j hj f hf

/-- A bounded continuous `x ↦ min C (a ‖x‖)`. -/
noncomputable def capNorm (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) :
    BoundedContinuousFunction (Fin k → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min C (a * ‖x‖), by fun_prop⟩ C (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 : 0 ≤ a * ‖x‖ := mul_nonneg ha (norm_nonneg _)
    have h2 : 0 ≤ a * ‖y‖ := mul_nonneg ha (norm_nonneg _)
    rw [abs_le]
    constructor
    · have := min_le_left C (a * ‖y‖); have := le_min hC h1; linarith
    · have := min_le_left C (a * ‖x‖); have := le_min hC h2; linarith)

lemma capNorm_apply (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a) (x : Fin k → ℝ) :
    capNorm C a hC ha x = min C (a * ‖x‖) := rfl

/-- `∫ min C (a ‖x‖) dν → 0` as `a → 0⁺` (along `a = 1/(m+1)`). -/
lemma capNorm_small (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν] (C : ℝ) (hC : 0 ≤ C)
    (ε : ℝ) (hε : 0 < ε) : ∃ a : ℝ, 0 < a ∧ ∫ x, min C (a * ‖x‖) ∂ν < ε := by
  have hlim : Tendsto (fun m : ℕ => ∫ x, min C ((1 / ((m : ℝ) + 1)) * ‖x‖) ∂ν) atTop
      (𝓝 (∫ _x, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun m => ?_)
      (integrable_const C) (fun m => ?_) ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine ae_of_all _ fun x => ?_
      have h1 : 0 ≤ (1 / ((m : ℝ) + 1)) * ‖x‖ := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hC h1)]
      exact min_le_left _ _
    · refine ae_of_all _ fun x => ?_
      have h0 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) * ‖x‖) atTop (𝓝 0) := by
        have := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖x‖
        simpa using this
      have := ((continuous_const (y := C)).min continuous_id).tendsto (0 : ℝ) |>.comp h0
      simpa [Function.comp_def, min_eq_right hC] using this
  rw [integral_zero] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩

/-- **Slutsky for affine perturbations, varying probability spaces.** -/
theorem affine_slutsky (ν : Measure (Fin k → ℝ)) [IsProbabilityMeasure ν]
    {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (X Y : ∀ j, Ω j → Fin k → ℝ)
    (hX : ∀ᶠ j in atTop, IsProbabilityMeasure (P j) ∧ AEMeasurable (X j) (P j))
    (hY : ∀ᶠ j in atTop, AEMeasurable (Y j) (P j))
    (c e : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1)) (he : Tendsto e atTop (𝓝 0))
    (hYX : ∀ᶠ j in atTop, ∀ ω, ‖Y j ω - c j • X j ω‖ ≤ e j)
    (hconv : ∀ g : BoundedContinuousFunction (Fin k → ℝ) ℝ,
      Tendsto (fun j => ∫ ω, g (X j ω) ∂(P j)) atTop (𝓝 (∫ x, g x ∂ν))) :
    ∀ g : BoundedContinuousFunction (Fin k → ℝ) ℝ,
      Tendsto (fun j => ∫ ω, g (Y j ω) ∂(P j)) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have hY' : ∀ᶠ j in atTop, IsProbabilityMeasure (P j) ∧ AEMeasurable (Y j) (P j) := by
    filter_upwards [hX, hY] with j h1 h2 using ⟨h1.1, h2⟩
  set ν' : ProbabilityMeasure (Fin k → ℝ) := ⟨ν, inferInstance⟩
  -- the laws of `Y` converge, by the Lipschitz criterion
  have hlaw : Tendsto (lawPM ν P Y) atTop (𝓝 ν') := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro f ⟨C, hC⟩ ⟨L, hL⟩
    have hfc : Continuous f := hL.continuous
    rw [tendsto_lawPM_iff ν P Y hY' f hfc]
    have hC0 : 0 ≤ C := by have := hC 0 0; simp at this; linarith
    set F : BoundedContinuousFunction (Fin k → ℝ) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨f, hfc⟩ C hC
    have hFX : Tendsto (fun j => ∫ ω, f (X j ω) ∂(P j)) atTop (𝓝 (∫ x, f x ∂ν)) :=
      hconv F
    show Tendsto _ atTop (𝓝 (∫ x, f x ∂ν))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨a, ha, haν⟩ := capNorm_small ν C hC0 (ε / 4) (by linarith)
    have hG := hconv (capNorm C a hC0 ha.le)
    simp only [capNorm_apply] at hG
    have ev1 : ∀ᶠ j in atTop, |∫ ω, f (X j ω) ∂(P j) - ∫ x, f x ∂ν| < ε / 4 := by
      have := (Metric.tendsto_nhds.mp hFX) (ε / 4) (by linarith)
      filter_upwards [this] with j hj; rwa [Real.dist_eq] at hj
    have ev2 : ∀ᶠ j in atTop, ∫ ω, min C (a * ‖X j ω‖) ∂(P j) < ε / 2 := by
      have := (Metric.tendsto_nhds.mp hG) (ε / 4) (by linarith)
      filter_upwards [this] with j hj
      rw [Real.dist_eq, abs_lt] at hj; linarith
    have ev3 : ∀ᶠ j in atTop, (L : ℝ) * |c j - 1| ≤ a := by
      have h1 : Tendsto (fun j => (L : ℝ) * |c j - 1|) atTop (𝓝 0) := by
        have : Tendsto (fun j => |c j - 1|) atTop (𝓝 0) := by
          have := (hc.sub_const 1).abs; simpa using this
        simpa using this.const_mul (L : ℝ)
      exact h1.eventually (ge_mem_nhds ha)
    have ev4 : ∀ᶠ j in atTop, (L : ℝ) * e j < ε / 4 := by
      have h1 : Tendsto (fun j => (L : ℝ) * e j) atTop (𝓝 0) := by
        simpa using he.const_mul (L : ℝ)
      exact h1.eventually (gt_mem_nhds (by linarith))
    obtain ⟨J, hJ⟩ := (hX.and (hY.and (hYX.and (ev1.and (ev2.and (ev3.and ev4)))))).exists_forall_of_atTop
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨⟨hPj, hXm⟩, hYm, hyx, e1, e2, e3, e4⟩ := hJ j hj
    rw [Real.dist_eq]
    -- pointwise bound
    have hpt : ∀ ω, |f (Y j ω) - f (X j ω)| ≤ L * e j + min C (a * ‖X j ω‖) := by
      intro ω
      have he0 : 0 ≤ e j := le_trans (norm_nonneg _) (hyx ω)
      have hd : ‖Y j ω - X j ω‖ ≤ e j + |c j - 1| * ‖X j ω‖ := by
        have : Y j ω - X j ω = (Y j ω - c j • X j ω) + (c j - 1) • X j ω := by
          rw [sub_smul, one_smul]; abel
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
        linarith [hyx ω]
      have hlip : |f (Y j ω) - f (X j ω)| ≤ L * ‖Y j ω - X j ω‖ := by
        have := hL.dist_le_mul (Y j ω) (X j ω)
        rwa [Real.dist_eq, dist_eq_norm] at this
      have hCb : |f (Y j ω) - f (X j ω)| ≤ C := by
        have := hC (Y j ω) (X j ω); rwa [Real.dist_eq] at this
      have hL0 : (0 : ℝ) ≤ L := L.2
      have hLe : (L : ℝ) * e j ≥ 0 := mul_nonneg hL0 he0
      rcases le_total C (a * ‖X j ω‖) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]
        have : (L : ℝ) * |c j - 1| * ‖X j ω‖ ≤ a * ‖X j ω‖ :=
          mul_le_mul_of_nonneg_right e3 (norm_nonneg _)
        nlinarith [norm_nonneg (X j ω)]
    have := hPj
    have hintY : Integrable (fun ω => f (Y j ω)) (P j) := by
      refine Integrable.of_bound (hfc.comp_aestronglyMeasurable hYm.aestronglyMeasurable)
        (‖f 0‖ + C) (ae_of_all _ fun ω => ?_)
      have := hC (Y j ω) 0
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at *
      have := abs_sub_abs_le_abs_sub (f (Y j ω)) (f 0); linarith
    have hintX : Integrable (fun ω => f (X j ω)) (P j) := by
      refine Integrable.of_bound (hfc.comp_aestronglyMeasurable hXm.aestronglyMeasurable)
        (‖f 0‖ + C) (ae_of_all _ fun ω => ?_)
      have := hC (X j ω) 0
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at *
      have := abs_sub_abs_le_abs_sub (f (X j ω)) (f 0); linarith
    have hintG : Integrable (fun ω => min C (a * ‖X j ω‖)) (P j) := by
      refine Integrable.of_bound (Continuous.comp_aestronglyMeasurable (g := fun x : Fin k → ℝ =>
        min C (a * ‖x‖)) (by fun_prop) hXm.aestronglyMeasurable) C (ae_of_all _ fun ω => ?_)
      have h1 : 0 ≤ a * ‖X j ω‖ := mul_nonneg ha.le (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hC0 h1)]; exact min_le_left _ _
    have hdiff : |∫ ω, f (Y j ω) ∂(P j) - ∫ ω, f (X j ω) ∂(P j)| ≤
        L * e j + ∫ ω, min C (a * ‖X j ω‖) ∂(P j) := by
      rw [← integral_sub hintY hintX]
      refine (abs_integral_le_integral_abs).trans ?_
      have : ∫ ω, (L * e j + min C (a * ‖X j ω‖)) ∂(P j) =
          L * e j + ∫ ω, min C (a * ‖X j ω‖) ∂(P j) := by
        rw [integral_add (integrable_const _) hintG, integral_const]; simp
      rw [← this]
      exact integral_mono (hintY.sub hintX).abs ((integrable_const _).add hintG) hpt
    have := abs_sub_le (∫ ω, f (Y j ω) ∂(P j)) (∫ ω, f (X j ω) ∂(P j)) (∫ x, f x ∂ν)
    linarith
  intro g
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlaw) g
  rwa [tendsto_lawPM_iff ν P Y hY' g g.continuous] at this


lemma meas_diffScaled (N l : ℕ) : Measurable (fun Q : ℕ → ℕ => diffScaled N Q l) := by
  have hm : ∀ m : ℕ, Measurable (fun Q : ℕ → ℕ => ((Q m : ℕ) : ℝ)) := fun m =>
    measurable_from_top.comp (measurable_pi_apply m)
  unfold diffScaled
  by_cases h0 : l = 0
  · simp only [h0, if_true]; exact measurable_const
  · by_cases h1 : l = 1
    · simp only [h0, h1, if_false, if_true]
      exact ((measurable_const.sub (hm 1)).div_const _).neg
    · simp only [h0, h1, if_false]
      exact (hm l).div_const _

lemma meas_clamp (m : ℕ) : Measurable (fun Q : ℕ → ℕ => fun l => min (Q l) m) :=
  measurable_pi_lambda _ fun l =>
    (measurable_from_top (f := fun x : ℕ => min x m)).comp (measurable_pi_apply l)

/-- One coordinate of the clamped, rescaled initial state. -/
lemma coord_bound (N n q : ℕ) (hnN : n ≤ N) (hq : q ≤ N) (hpos : 0 < N - n) (l : ℕ) (hl : 1 ≤ l)
    (Q : ℕ → ℕ) (hQl : Q l = q) :
    |diffScaled (N - n) (fun i => min (Q i) (N - n)) l -
        (Real.sqrt N / Real.sqrt ((N - n : ℕ) : ℝ)) * diffScaled N Q l| ≤
      (n : ℝ) / Real.sqrt ((N - n : ℕ) : ℝ) := by
  have hNb : (((N - n : ℕ) : ℕ) : ℝ) = (N : ℝ) - n := by rw [Nat.cast_sub hnN]
  have hsb : 0 < Real.sqrt ((N - n : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hqR : (q : ℝ) ≤ N := by exact_mod_cast hq
  have hmin : ((min q (N - n) : ℕ) : ℝ) = min (q : ℝ) ((N : ℝ) - n) := by
    rw [Nat.cast_min, hNb]
  -- reduce to `|B − A| / √N̄ ≤ n / √N̄`
  have key : ∀ A B : ℝ, |B - A| ≤ n →
      |B / Real.sqrt ((N - n : ℕ) : ℝ) -
        (Real.sqrt N / Real.sqrt ((N - n : ℕ) : ℝ)) * (A / Real.sqrt N)| ≤
        (n : ℝ) / Real.sqrt ((N - n : ℕ) : ℝ) := by
    intro A B hAB
    have : B / Real.sqrt ((N - n : ℕ) : ℝ) -
        (Real.sqrt N / Real.sqrt ((N - n : ℕ) : ℝ)) * (A / Real.sqrt N) =
        (B - A) / Real.sqrt ((N - n : ℕ) : ℝ) := by
      field_simp
    rw [this, abs_div, abs_of_pos hsb]
    exact div_le_div_of_nonneg_right hAB hsb.le
  have hl0 : l ≠ 0 := by omega
  unfold diffScaled
  simp only [hl0, if_false]
  by_cases h1 : l = 1
  · subst h1
    simp only [if_true]
    set B : ℝ := ((N - n : ℕ) : ℝ) - ((min (Q 1) (N - n) : ℕ) : ℝ)
    set A : ℝ := (N : ℝ) - (Q 1 : ℝ)
    have e : -(B / Real.sqrt ((N - n : ℕ) : ℝ)) -
        Real.sqrt N / Real.sqrt ((N - n : ℕ) : ℝ) * -(A / Real.sqrt N) =
        -(B / Real.sqrt ((N - n : ℕ) : ℝ) -
        (Real.sqrt N / Real.sqrt ((N - n : ℕ) : ℝ) * (A / Real.sqrt N))) := by ring
    rw [e, abs_neg]
    apply key
    simp only [A, B]
    rw [hQl, hmin, hNb]
    rcases min_cases (q : ℝ) ((N : ℝ) - n) with ⟨hm, _⟩ | ⟨hm, hlt⟩ <;> rw [hm] <;>
      rw [abs_le] <;> constructor <;> linarith
  · simp only [h1, if_false]
    have := key (q : ℝ) ((min (Q l) (N - n) : ℕ) : ℝ)
    rw [hQl, hmin] at this ⊢
    apply this
    rcases min_cases (q : ℝ) ((N : ℝ) - n) with ⟨hm, _⟩ | ⟨hm, hlt⟩ <;> rw [hm] <;>
      rw [abs_le] <;> constructor <;> push_cast <;> linarith


/-- Scalar limits: `c = √N/√(N−n) → 1` and `e = n/√(N−n) → 0`. -/
lemma scal_limits (Ns n : ℕ → ℕ) (hN : Tendsto Ns atTop atTop)
    (hn : Tendsto (fun j => (n j : ℝ) / Real.sqrt (Ns j)) atTop (𝓝 0)) :
    (∀ᶠ j in atTop, n j ≤ Ns j ∧ 0 < Ns j - n j) ∧
    Tendsto (fun j => Real.sqrt (Ns j) / Real.sqrt ((Ns j - n j : ℕ) : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun j => (n j : ℝ) / Real.sqrt ((Ns j - n j : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hNR : Tendsto (fun j => ((Ns j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hsq : Tendsto (fun j => Real.sqrt (Ns j)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hNR
  have hinv : Tendsto (fun j => 1 / Real.sqrt (Ns j)) atTop (𝓝 0) := by
    refine hsq.inv_tendsto_atTop.congr fun j => ?_
    simp [one_div]
  have ev : ∀ᶠ j in atTop, n j ≤ Ns j ∧ 0 < Ns j - n j ∧ 4 ≤ Ns j ∧
      (n j : ℝ) / Real.sqrt (Ns j) < 1 / 2 := by
    filter_upwards [hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hN.eventually_ge_atTop 4] with j h1 h2
    have hs : 0 < Real.sqrt (Ns j) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Ns j))
    have hsN : Real.sqrt (Ns j) ≤ Ns j := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (1 : ℝ) ≤ Ns j := by exact_mod_cast (by omega : 1 ≤ Ns j)
      nlinarith
    have hlt : (n j : ℝ) < Ns j / 2 := by
      rw [div_lt_iff₀ hs] at h1; nlinarith
    have : n j < Ns j := by exact_mod_cast (by linarith : (n j : ℝ) < Ns j)
    refine ⟨this.le, by omega, h2, h1⟩
  -- ratio `(N − n)/N → 1`
  have hratio : Tendsto (fun j => ((Ns j - n j : ℕ) : ℝ) / Ns j) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j => 1 - ((n j : ℝ) / Real.sqrt (Ns j)) * (1 / Real.sqrt (Ns j)))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hn.mul hinv)
    refine h1.congr' ?_
    filter_upwards [ev] with j ⟨hle, _, h4, _⟩
    have hN0 : (0 : ℝ) < Ns j := by exact_mod_cast (by omega : 0 < Ns j)
    have hsq2 : Real.sqrt (Ns j) * Real.sqrt (Ns j) = Ns j := Real.mul_self_sqrt hN0.le
    rw [Nat.cast_sub hle]
    field_simp
    rw [Real.sq_sqrt hN0.le]
    ring
  have hc' : Tendsto (fun j => Real.sqrt (((Ns j - n j : ℕ) : ℝ) / Ns j)) atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp hratio
    rw [Real.sqrt_one] at this
    exact this
  have hc : Tendsto (fun j => Real.sqrt (Ns j) / Real.sqrt ((Ns j - n j : ℕ) : ℝ)) atTop
      (𝓝 1) := by
    have := hc'.inv₀ (by norm_num)
    rw [inv_one] at this
    refine this.congr' ?_
    filter_upwards [ev] with j ⟨hle, hpos, h4, _⟩
    rw [Real.sqrt_div' _ (by positivity), inv_div]
  refine ⟨ev.mono fun j h => ⟨h.1, h.2.1⟩, hc, ?_⟩
  have := hn.mul hc
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [ev] with j ⟨hle, hpos, h4, _⟩
  have hs : 0 < Real.sqrt (Ns j) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < Ns j))
  field_simp

theorem init_clamp (β : ℝ) (b : ℕ∞) (k : ℕ) (ν : Measure (Fin k → ℝ)) (Ns d : ℕ → ℕ)
    (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)] (P : ∀ j, Measure (Ω j))
    (Q₀ : ∀ j, Ω j → ℕ → ℕ) (E : ∀ j, Ω j → ℕ → ℝ) (M : ∀ j, Ω j → ℕ → Mark)
    (h : IsHWSequence β b k ν Ns d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun j => (n j : ℝ) / Real.sqrt (Ns j)) atTop (𝓝 0)) :
    ∀ g : BoundedContinuousFunction (Fin k → ℝ) ℝ,
      Tendsto (fun j => ∫ ω, g (fun i : Fin k =>
        diffScaled (Ns j - n j) (fun l => min (Q₀ j ω l) (Ns j - n j)) ((i : ℕ) + 1)) ∂(P j))
        atTop (𝓝 (∫ x, g x ∂ν)) := by
  have := h.init_law
  obtain ⟨evn, hc, he⟩ := scal_limits Ns n h.servers_tendsto hn
  set X : ∀ j, Ω j → Fin k → ℝ := fun j ω i => diffScaled (Ns j) (Q₀ j ω) ((i : ℕ) + 1)
  set Y : ∀ j, Ω j → Fin k → ℝ := fun j ω i =>
    diffScaled (Ns j - n j) (fun l => min (Q₀ j ω l) (Ns j - n j)) ((i : ℕ) + 1)
  refine affine_slutsky ν P X Y ?_ ?_ _ _ hc he ?_ h.init_conv
  · filter_upwards [h.system] with j hs
    refine ⟨hs.isProb, Measurable.aemeasurable ?_⟩
    exact measurable_pi_lambda _ fun i =>
      (meas_diffScaled (Ns j) ((i : ℕ) + 1)).comp hs.meas_init
  · filter_upwards [h.system] with j hs
    refine Measurable.aemeasurable ?_
    exact measurable_pi_lambda _ fun i =>
      ((meas_diffScaled (Ns j - n j) ((i : ℕ) + 1)).comp (meas_clamp (Ns j - n j))).comp
        hs.meas_init
  · filter_upwards [h.system, evn] with j hs ⟨hle, hpos⟩ ω
    have hsb : 0 < Real.sqrt ((Ns j - n j : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    obtain ⟨h0, hanti, _⟩ := hs.init_occ ω
    have hq : Q₀ j ω ((i : ℕ) + 1) ≤ Ns j := by
      have := hanti (Nat.zero_le ((i : ℕ) + 1)); rw [h0] at this; exact this
    rw [Real.norm_eq_abs]
    exact coord_bound (Ns j) (n j) _ hle hq hpos _ (by omega) _ rfl

end PowerOfDUniversality.Diffusion.InitD

open PowerOfDUniversality.Diffusion in
theorem solution (β : ℝ) (b : ℕ∞) (k : ℕ) (ν : Measure (Fin k → ℝ))
    (Ns d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
    (P : ∀ j, Measure (Ω j)) (Q₀ : ∀ j, Ω j → ℕ → ℕ) (E : ∀ j, Ω j → ℕ → ℝ)
    (M : ∀ j, Ω j → ℕ → Mark) (h : IsHWSequence β b k ν Ns d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun j => (n j : ℝ) / Real.sqrt (Ns j)) atTop (𝓝 0)) :
    ∀ g : BoundedContinuousFunction (Fin k → ℝ) ℝ,
      Tendsto (fun j => ∫ ω, g (fun i : Fin k =>
        diffScaled (Ns j - n j) (fun l => min (Q₀ j ω l) (Ns j - n j)) ((i : ℕ) + 1)) ∂(P j))
        atTop (𝓝 (∫ x, g x ∂ν)) :=
  PowerOfDUniversality.Diffusion.InitD.init_clamp β b k ν Ns d lam P Q₀ E M h n hn
