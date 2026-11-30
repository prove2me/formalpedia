-- Prove2me | solution 1 for EthierKurtz.tid_exists_small_oscillation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:58:12.662596+00:00
-- url     : https://prove2.me/submissions/b104b65d-ce86-478e-bd95-2f796d575141

import Theorems.hex_42.hex_a0.Thm_EthierKurtz_tid_krylov_estimate
import Theorems.hex_3c.hex_c9.Thm_EthierKurtz_ex_smooth_exists
import Theorems.hex_6b.hex_4e.Thm_EthierKurtz_ex_compactness
import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion
import Mathlib
-- ===== slim generator lemmas =====
section EXslim
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction RealInnerProductSpace ContDiff

namespace EthierKurtz.EX

variable {d : ℕ}

lemma coord_eq_inner (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    x i = ⟪EuclideanSpace.single i (1 : ℝ), x⟫ := by
  rw [EuclideanSpace.inner_single_left]; simp

lemma vec_eq_sum (x : EuclideanSpace ℝ (Fin d)) :
    x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

lemma fderiv_fderiv_apply_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (z u w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => fderiv ℝ f y w) z u = fderiv ℝ (fderiv ℝ f) z u w := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  rw [fderiv_clm_apply (hd z) (differentiableAt_const w)]
  simp

lemma diffusionOperator_const_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (β z : EuclideanSpace ℝ (Fin d)) :
    diffusionOperator (fun _ => A) (fun _ => β) f z =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (A (EuclideanSpace.single j 1)) i *
        fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ f z β := by
  simp only [diffusionOperator, fderiv_fderiv_apply_eq hf]

/-- uniform bounds on first and second partial derivatives of a test function -/
lemma deriv_entry_bounds {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (i j : Fin d), |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ C ∧
      |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ C := by
  have hD1c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv (by norm_num)
  have h1 : ∀ i : Fin d, ∃ C, ∀ x, |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ C := by
    intro i
    have hc : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) := by fun_prop
    have hs : HasCompactSupport fun x => fderiv ℝ f x (EuclideanSpace.single i 1) := by
      apply hfc.mono'
      intro x hx
      by_contra hxs
      apply hx
      have h1 : x ∉ tsupport (fderiv ℝ f) := fun h => hxs (tsupport_fderiv_subset ℝ h)
      simp [image_eq_zero_of_notMem_tsupport h1]
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨C, fun x => by simpa using hC x⟩
  have h2 : ∀ i j : Fin d, ∃ C, ∀ x, |fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)| ≤ C := by
    intro i j
    have hc : Continuous fun x => fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by fun_prop
    have hs : HasCompactSupport fun x => fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
      apply hfc.mono'
      intro x hx
      by_contra hxs
      apply hx
      have h1 : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h =>
        hxs (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
      simp [image_eq_zero_of_notMem_tsupport h1]
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨C, fun x => by simpa using hC x⟩
  choose C1 hC1 using h1
  choose C2 hC2 using h2
  refine ⟨∑ i, |C1 i| + ∑ i, ∑ j, |C2 i j|, by positivity, fun x i j => ⟨?_, ?_⟩⟩
  · refine (hC1 i x).trans ((le_abs_self _).trans ?_)
    have := Finset.single_le_sum (f := fun i => |C1 i|) (fun _ _ => by positivity) (Finset.mem_univ i)
    have h0 : (0 : ℝ) ≤ ∑ i, ∑ j, |C2 i j| := by positivity
    linarith
  · refine (hC2 i j x).trans ((le_abs_self _).trans ?_)
    have h3 := Finset.single_le_sum (f := fun j => |C2 i j|) (fun _ _ => by positivity)
      (Finset.mem_univ j)
    have h4 := Finset.single_le_sum (f := fun i => ∑ j, |C2 i j|) (fun _ _ => by positivity)
      (Finset.mem_univ i)
    have h0 : (0 : ℝ) ≤ ∑ i, |C1 i| := by positivity
    linarith

/-- the generator at time `t` -/
noncomputable def genG
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diffusionOperator (fun x => a (t, x)) (fun x => bb (t, x)) f z

lemma genG_eq_const (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) :
    genG a bb f t z = diffusionOperator (fun _ => a (t, z)) (fun _ => bb (t, z)) f z := rfl

lemma continuous_genG {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous bb) :
    Continuous (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => genG a bb f z.1 z.2) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hD1c : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv (by simp)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv (by norm_num)
  simp only [genG_eq_const, diffusionOperator_const_eq hf2]
  refine Continuous.add (continuous_const.mul (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => ?_)) ?_
  · refine Continuous.mul ?_ ?_
    · exact (PiLp.continuous_apply 2 _ i).comp (ha.clm_apply continuous_const)
    · exact ((hD2c.comp continuous_snd).clm_apply continuous_const).clm_apply continuous_const
  · exact (hD1c.comp continuous_snd).clm_apply hb

lemma genG_bound {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ CG : ℝ, 0 ≤ CG ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      (∀ z, ‖a z‖ ≤ M) → (∀ z, ‖bb z‖ ≤ M) → ∀ t z, |genG a bb f t z| ≤ CG := by
  obtain ⟨C, hC0, hC⟩ := deriv_entry_bounds hf hfc
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨(1 / 2) * ((d : ℝ) ^ 2 * (M * C)) + d * (M * C), by positivity, ?_⟩
  intro a bb ha hb t z
  rw [genG_eq_const, diffusionOperator_const_eq hf2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, (a (t, z) (EuclideanSpace.single j 1)) i *
          fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
        ≤ ∑ i : Fin d, ∑ j : Fin d, M * C := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          refine mul_le_mul ?_ (hC z i j).2 (abs_nonneg _) hM
          have h1 := PiLp.norm_apply_le (a (t, z) (EuclideanSpace.single j 1)) i
          rw [Real.norm_eq_abs] at h1
          refine h1.trans (((a (t, z)).le_opNorm _).trans ?_)
          rw [EuclideanSpace.norm_single, norm_one, mul_one]; exact ha _
      _ = (d : ℝ) ^ 2 * (M * C) := by simp; ring
  · rw [vec_eq_sum (bb (t, z)), map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |fderiv ℝ f z ((bb (t, z)) i • EuclideanSpace.single i 1)| ≤ ∑ _i : Fin d, M * C := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul]
          refine mul_le_mul ?_ (hC z i i).1 (abs_nonneg _) hM
          have h1 := PiLp.norm_apply_le (bb (t, z)) i
          rw [Real.norm_eq_abs] at h1
          exact h1.trans (hb _)
      _ = d * (M * C) := by simp

lemma genG_eq_zero_of_notMem {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ tsupport f) : genG a bb f t x = 0 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have h1 : x ∉ tsupport (fderiv ℝ f) := fun h => hx (tsupport_fderiv_subset ℝ h)
  have h2 : x ∉ tsupport (fderiv ℝ (fderiv ℝ f)) := fun h =>
    hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))
  rw [genG_eq_const, diffusionOperator_const_eq hf2, image_eq_zero_of_notMem_tsupport h1,
    image_eq_zero_of_notMem_tsupport h2]
  simp

lemma continuous_genG_real {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {bb : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous bb) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => genG a bb f p.1.toNNReal p.2) := by
  have h1 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1.toNNReal, p.2)) :=
    (continuous_real_toNNReal.comp continuous_fst).prodMk continuous_snd
  have h2 := (continuous_genG hf ha hb (f := f)).comp h1
  refine h2.congr fun p => ?_
  rfl

lemma map_eq_of_fdd {Ωs : ℕ → Type} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d)) (hX0 : ∀ n, Measurable (X n 0))
    {Ω' : Type} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY0 : Measurable (Y 0))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h0 : ∀ n, Measure.map (X n 0) (P n) = μ) (φ : ℕ → ℕ)
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X (φ n) (t i) w) ∂P (φ n)) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q))) :
    Measure.map (Y 0) Q = μ := by
  haveI : IsProbabilityMeasure (Measure.map (Y 0) Q) := Measure.isProbabilityMeasure_map hY0.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  let F : (Fin 1 → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
    g.compContinuous ⟨fun x => x 0, continuous_apply 0⟩
  have h1 := hfdd 1 (fun _ => 0) F
  have e1 : ∀ n, ∫ w, F (fun i => X (φ n) ((fun _ => (0 : ℝ≥0)) i) w) ∂P (φ n) = ∫ x, g x ∂μ := by
    intro n
    rw [← h0 (φ n), integral_map (hX0 (φ n)).aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  have e2 : ∫ w, F (fun i => Y ((fun _ => (0 : ℝ≥0)) i) w) ∂Q = ∫ x, g x ∂(Measure.map (Y 0) Q) := by
    rw [integral_map hY0.aemeasurable g.continuous.aestronglyMeasurable]
    rfl
  simp_rw [e1] at h1
  rw [e2] at h1
  exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

end EthierKurtz.EX
end EXslim

-- ===== EXLimit =====
section EXLimit_sec

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EthierKurtz.EX

variable {d : ℕ}

lemma measurable_time_comp {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) :
    Measurable (fun p : ℝ × Ω => G p.1 (X p.1.toNNReal p.2)) := by
  have h1 : Measurable (fun p : ℝ × Ω => X p.1.toNNReal p.2) :=
    hX.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  exact hGm.comp (measurable_fst.prodMk h1)

/-- Fubini for the time integral in the martingale-problem functional -/
lemma integral_time_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ)
    (hHb : ∀ w, |H w| ≤ CH) (s t : ℝ) (hst : s ≤ t) :
    ∫ w, (∫ u in s..t, G u (X u.toNNReal w)) * H w ∂P =
      ∫ u in Set.Ioc s t, ∫ w, G u (X u.toNNReal w) * H w ∂P := by
  have hm := measurable_time_comp X hX G hGm
  have hF : Integrable (Function.uncurry fun (w : Ω) (u : ℝ) => G u (X u.toNNReal w) * H w)
      (P.prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.of_bound ?_ (CG * CH) (ae_of_all _ fun p => ?_)
    · exact ((hm.comp measurable_swap).mul (hHm.comp measurable_fst)).aestronglyMeasurable
    · obtain ⟨w, u⟩ := p
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) (le_trans (abs_nonneg _) (hGb 0 0))
  rw [← integral_integral_swap hF]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [intervalIntegral.integral_of_le hst, integral_mul_const]

/-- convergence of the time-integral term under finite-dimensional convergence -/
lemma tendsto_time_integral {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (hGc : ∀ u, Continuous (G u)) (CG : ℝ) (hGb : ∀ u x, |G u x| ≤ CG)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (s t : ℝ) (hst : s ≤ t) :
    Tendsto (fun n => ∫ w, (∫ u in s..t, G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, (∫ u in s..t, G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hCG0 : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  have hHmX : ∀ n, Measurable (fun w => ∏ i, hh i (X n (r i) w)) := fun n =>
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp ((hX n).comp (measurable_const.prodMk measurable_id))
  have hHmY : Measurable (fun w => ∏ i, hh i (Y (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hY.comp (measurable_const.prodMk measurable_id))
  rw [show (fun n => ∫ w, (∫ u in s..t, G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n) =
      fun n => ∫ u in Set.Ioc s t, ∫ w, G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w) ∂P n from
      funext fun n => integral_time_swap (P n) (X n) (hX n) G hGm CG hGb _ (hHmX n) CH
        (fun w => hHb _) s t hst]
  rw [integral_time_swap Q Y hY G hGm CG hGb _ hHmY CH (fun w => hHb _) s t hst]
  refine tendsto_integral_of_dominated_convergence (fun _ => CG * CH) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
  · -- measurability in `u`
    have hm := measurable_time_comp (X n) (hX n) G hGm
    have : Measurable (Function.uncurry fun (u : ℝ) (w : Ωs n) =>
        G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w)) :=
      hm.mul ((hHmX n).comp measurable_snd)
    exact (this.stronglyMeasurable.integral_prod_right' (ν := P n)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ w, |G u (X n u.toNNReal w) * ∏ i, hh i (X n (r i) w)| ∂P n ≤ ∫ w, CG * CH ∂P n :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun w => by
              simp only [abs_mul]; exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) hCG0)
      _ = CG * CH := by simp
  · -- finite-dimensional convergence at times `(u, r)`
    let F : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => G u (x 0) * ∏ i, hh i (x i.succ), by
          refine ((hGc u).comp (continuous_apply 0)).mul (continuous_finset_prod _ fun i _ => ?_)
          exact (hh i).continuous.comp (continuous_apply _)⟩ (2 * (CG * CH)) (fun x y => by
          simp only [ContinuousMap.coe_mk, Real.dist_eq]
          refine (abs_sub _ _).trans ?_
          have h1 : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
              |G u (z 0) * ∏ i, hh i (z i.succ)| ≤ CG * CH := fun z => by
            rw [abs_mul]; exact mul_le_mul (hGb _ _) (hHb _) (abs_nonneg _) hCG0
          linarith [h1 x, h1 y])
    have := hfdd (k + 1) (Fin.cons u.toNNReal r) F
    simpa [F, Fin.cons_zero, Fin.cons_succ] using this

lemma measurable_time_integral {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (s t : ℝ) (hst : s ≤ t) :
    StronglyMeasurable (fun w => ∫ u in s..t, G u (X u.toNNReal w)) := by
  have hm := measurable_time_comp X hX G hGm
  simp_rw [intervalIntegral.integral_of_le hst]
  exact hm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Set.Ioc s t))

lemma abs_time_integral_le (g : ℝ → ℝ) (CG : ℝ) (hg : ∀ u, |g u| ≤ CG) (s t : ℝ) (hst : s ≤ t) :
    |∫ u in s..t, g u| ≤ CG * (t - s) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := g) (C := CG)
    (fun u _ => by rw [Real.norm_eq_abs]; exact hg u)
  have e : |t - s| = t - s := abs_of_nonneg (sub_nonneg.mpr hst)
  rw [Real.norm_eq_abs, e] at this; exact this

lemma integrable_mp_integrand {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ)
    (hfb : ∀ x, |f x| ≤ Cf) (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ) (hHb : ∀ w, |H w| ≤ CH)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Integrable (fun w => (f (X t w) - f (X s w) -
      ∫ u in (s : ℝ)..(t : ℝ), G u (X u.toNNReal w)) * H w) P := by
  have hXt : ∀ τ, Measurable (X τ) := fun τ => hX.comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound ?_ ((Cf + Cf + CG * ((t : ℝ) - s)) * CH) (ae_of_all _ fun w => ?_)
  · refine AEStronglyMeasurable.mul ?_ hHm.aestronglyMeasurable
    refine ((hf.measurable.comp (hXt t)).sub (hf.measurable.comp (hXt s))).aestronglyMeasurable.sub ?_
    exact (measurable_time_integral X hX G hGm s t hst).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have hCH : 0 ≤ CH := le_trans (abs_nonneg _) (hHb w)
    refine mul_le_mul_of_nonneg_right ?_ hCH |>.trans' (mul_le_mul_of_nonneg_left (hHb w) (abs_nonneg _))
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfb _) (hfb _))) ?_)
    exact abs_time_integral_le _ CG (fun u => hGb _ _) s t hst

/-- convergence of a single-time term under finite-dimensional convergence -/
lemma tendsto_point_term {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) (τ : ℝ≥0) :
    Tendsto (fun n => ∫ w, f (X n τ w) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, f (Y τ w) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  let F : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => f (x 0) * ∏ i, hh i (x i.succ), by
        refine (hf.comp (continuous_apply 0)).mul (continuous_finset_prod _ fun i _ => ?_)
        exact (hh i).continuous.comp (continuous_apply _)⟩ (2 * (Cf * CH)) (fun x y => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        refine (abs_sub _ _).trans ?_
        have h1 : ∀ z : Fin (k + 1) → EuclideanSpace ℝ (Fin d),
            |f (z 0) * ∏ i, hh i (z i.succ)| ≤ Cf * CH := fun z => by
          rw [abs_mul]; exact mul_le_mul (hfb _) (hHb _) (abs_nonneg _) hCf0
        linarith [h1 x, h1 y])
  have := hfdd (k + 1) (Fin.cons τ r) F
  simpa [F, Fin.cons_zero, Fin.cons_succ] using this


lemma mp_integral_split {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hZ : Measurable (fun z : ℝ≥0 × Ω => Z z.1 z.2)) (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ)
    (hfb : ∀ x, |f x| ≤ Cf) (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    ∫ w, (f (Z t w) - f (Z s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) *
        ∏ i, hh i (Z (r i) w) ∂ρ =
      ∫ w, f (Z t w) * ∏ i, hh i (Z (r i) w) ∂ρ - ∫ w, f (Z s w) * ∏ i, hh i (Z (r i) w) ∂ρ -
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) * ∏ i, hh i (Z (r i) w) ∂ρ := by
  have hst' : (s : ℝ) ≤ t := hst
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hHm : Measurable (fun w => ∏ i, hh i (Z (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hZ.comp (measurable_const.prodMk measurable_id))
  have hZt : ∀ τ, Measurable (Z τ) := fun τ => hZ.comp (measurable_const.prodMk measurable_id)
  have hCf0 : 0 ≤ Cf := le_trans (abs_nonneg _) (hfb 0)
  have hi : ∀ τ, Integrable (fun w => f (Z τ w) * ∏ i, hh i (Z (r i) w)) ρ := fun τ =>
    Integrable.of_bound ((hf.measurable.comp (hZt τ)).mul hHm).aestronglyMeasurable (Cf * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfb _) (hHb _) (abs_nonneg _) hCf0)
  have hj : Integrable (fun w => (∫ u in (s : ℝ)..(t : ℝ), G u (Z u.toNNReal w)) *
      ∏ i, hh i (Z (r i) w)) ρ :=
    Integrable.of_bound (((measurable_time_integral Z hZ G hGm s t hst').aestronglyMeasurable).mul
      hHm.aestronglyMeasurable) (CG * ((t : ℝ) - s) * CH)
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_time_integral_le _ CG (fun u => hGb _ _) s t hst') (hHb _)
          (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) (hGb 0 0)) (sub_nonneg.mpr hst')))
  simp_rw [sub_mul]
  rw [integral_sub ?_ hj, integral_sub (hi t) (hi s)]
  exact (hi t).sub (hi s)

/-- convergence of the full martingale-problem functional -/
lemma tendsto_mp_functional {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (hGc : ∀ u, Continuous (G u)) (CG : ℝ) (hGb : ∀ u x, |G u x| ≤ CG)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (s t : ℝ≥0) (hst : s ≤ t)
    (k : ℕ) (r : Fin k → ℝ≥0) (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ) :
    Tendsto (fun n => ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n)
      atTop (𝓝 (∫ w, (f (Y t w) - f (Y s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)) := by
  have hst' : (s : ℝ) ≤ t := hst
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  rw [show (fun n => ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n) =
      fun n => ∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n from
      funext fun n => mp_integral_split (P n) (X n) (hX n) G hGm CG hGb f hf Cf hfb s t hst k r hh,
      mp_integral_split Q Y hY G hGm CG hGb f hf Cf hfb s t hst k r hh]
  refine ((tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh t).sub
    (tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh s)).sub ?_
  exact tendsto_time_integral P X hX Q Y hY hfdd G hGm hGc CG hGb k r hh s t hst'

end EthierKurtz.EX

end EXLimit_sec

-- ===== EXMollify =====
section EXMollify_sec

open MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal Convolution ContDiff

namespace EthierKurtz.EX

variable {d : ℕ}

/-- radius `1/(n+1)` -/
noncomputable def mrad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma mrad_pos (n : ℕ) : 0 < mrad n := by unfold mrad; positivity

lemma tendsto_mrad : Tendsto mrad atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall mrad_pos⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- a bump of outer radius `1/(n+1)` and inner radius half of it -/
noncomputable def mbump {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (n : ℕ) :
    ContDiffBump (0 : G) :=
  ⟨mrad n / 2, mrad n, by have := mrad_pos n; positivity, by have := mrad_pos n; linarith⟩

instance instIsAddHaarVolProd : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
  show (volume.prod volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure
  infer_instance

/-- the product mollifier on `ℝ × ℝ^d` -/
noncomputable def kern (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (mbump n : ContDiffBump (0 : ℝ)).normed volume z.1 *
    (mbump n : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed volume z.2

lemma kern_nonneg (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : 0 ≤ kern n z :=
  mul_nonneg (ContDiffBump.nonneg_normed _ _) (ContDiffBump.nonneg_normed _ _)

lemma kern_contDiff (n : ℕ) : ContDiff ℝ ∞ (kern (d := d) n) := by
  unfold kern
  exact (((mbump n : ContDiffBump (0 : ℝ)).contDiff_normed (μ := volume) (n := ⊤)).comp contDiff_fst).mul
    (((mbump n : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).contDiff_normed (μ := volume) (n := ⊤)).comp
      contDiff_snd)

lemma kern_eq_zero (n : ℕ) (z : ℝ × EuclideanSpace ℝ (Fin d)) (hz : mrad n ≤ ‖z‖) :
    kern n z = 0 := by
  unfold kern
  rw [Prod.norm_def] at hz
  rcases le_max_iff.mp hz with h | h
  · have : z.1 ∉ Function.support ((mbump n : ContDiffBump (0 : ℝ)).normed volume) := by
      rw [ContDiffBump.support_normed_eq]
      simp only [mem_ball, dist_zero_right, not_lt]
      exact h
    rw [Function.notMem_support.mp this, zero_mul]
  · have : z.2 ∉ Function.support
        ((mbump n : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed volume) := by
      rw [ContDiffBump.support_normed_eq]
      simp only [mem_ball, dist_zero_right, not_lt]
      exact h
    rw [Function.notMem_support.mp this, mul_zero]

lemma kern_hasCompactSupport (n : ℕ) : HasCompactSupport (kern (d := d) n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin d)) (mrad n))
    fun z hz => kern_eq_zero n z ?_
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  exact hz.le

lemma integral_kern (n : ℕ) : ∫ z, kern (d := d) n z = 1 := by
  unfold kern
  rw [show (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) = volume.prod volume from rfl,
    integral_prod_mul, ContDiffBump.integral_normed, ContDiffBump.integral_normed, one_mul]

lemma integral_kern_sub (n : ℕ) (z0 : ℝ × EuclideanSpace ℝ (Fin d)) :
    ∫ y, kern n (z0 - y) = 1 := by
  rw [integral_sub_left_eq_self (fun y => kern n y), integral_kern]

lemma measureReal_closedBall_prod (z0 : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).real (closedBall z0 r) =
      (volume : Measure ℝ).real (closedBall z0.1 r) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (closedBall z0.2 r) := by
  rw [← closedBall_prod_same]
  simp only [Measure.real]
  rw [show (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) = volume.prod volume from rfl,
    Measure.prod_prod, ENNReal.toReal_mul]

lemma kern_le (n : ℕ) (z0 y : ℝ × EuclideanSpace ℝ (Fin d)) :
    kern n (z0 - y) ≤ (2 : ℝ) ^ (1 + d) /
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).real (closedBall z0 (mrad n)) := by
  have hR := (mbump n : ContDiffBump (0 : ℝ)).normed_le_div_measure_closedBall_rOut
    (μ := volume) 2 (by show mrad n ≤ 2 * (mrad n / 2); linarith) (z0 - y).1
  have hE := (mbump n : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed_le_div_measure_closedBall_rOut
    (μ := volume) 2 (by show mrad n ≤ 2 * (mrad n / 2); linarith) (z0 - y).2
  simp only [Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin] at hR hE
  rw [measureReal_closedBall_prod]
  have e1 : (volume : Measure ℝ).real (closedBall z0.1 (mrad n)) =
      (volume : Measure ℝ).real (closedBall (0 : ℝ) (mrad n)) := by
    exact Measure.addHaar_real_closedBall_center _ _ _
  have e2 : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (closedBall z0.2 (mrad n)) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (closedBall (0 : EuclideanSpace ℝ (Fin d)) (mrad n)) :=
    Measure.addHaar_real_closedBall_center _ _ _
  rw [e1, e2, pow_add, ← div_mul_div_comm]
  unfold kern
  exact mul_le_mul hR hE (ContDiffBump.nonneg_normed _ _) (le_trans (ContDiffBump.nonneg_normed _ _) hR)

/-- mollification at scale `1/(n+1)` -/
noncomputable def moll {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → F) : ℝ × EuclideanSpace ℝ (Fin d) → F :=
  kern n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

section moll

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma moll_apply (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    moll n g z = ∫ y, kern n y • g (z - y) := by
  simp only [moll, convolution_def, ContinuousLinearMap.lsmul_apply]

lemma ae_tendsto_moll (g : ℝ × EuclideanSpace ℝ (Fin d) → F) (hg : LocallyIntegrable g volume) :
    ∀ᵐ z0, Tendsto (fun n => moll n g z0) atTop (𝓝 (g z0)) := by
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))).ae_tendsto_average_norm_sub hg] with z0 h0
  simp only [moll, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  have := (h0.comp (Besicovitch.tendsto_filterAt volume z0)).comp tendsto_mrad
  apply tendsto_integral_smul_of_tendsto_average_norm_sub ((2 : ℝ) ^ (1 + d)) this
  · exact Eventually.of_forall fun n => hg.integrableOn_isCompact (isCompact_closedBall _ _)
  · exact tendsto_const_nhds.congr fun n => (integral_kern_sub n z0).symm
  · filter_upwards with n
    intro y hy
    by_contra h
    apply hy
    apply kern_eq_zero
    simp only [Function.comp, mem_closedBall, dist_eq_norm, not_le] at h
    rw [norm_sub_rev]; exact h.le
  · filter_upwards with n y
    rw [abs_of_nonneg (kern_nonneg _ _)]; exact kern_le n z0 y

lemma integrable_kern (n : ℕ) : Integrable (kern (d := d) n) :=
  (kern_contDiff n).continuous.integrable_of_hasCompactSupport (kern_hasCompactSupport n)

lemma integrable_kern_smul (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => kern n y • g (z - y)) := by
  have hm : AEStronglyMeasurable (fun y => g (z - y)) volume :=
    hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume z)
  exact (integrable_kern n).smul_bdd B hm (ae_of_all _ fun y => hB _)

lemma norm_moll_le (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖moll n g z‖ ≤ B := by
  rw [moll_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ y, ‖kern n y • g (z - y)‖ ≤ ∫ y, kern n y * B := by
        refine integral_mono (integrable_kern_smul n g hg B hB z).norm
          ((integrable_kern n).mul_const B) fun y => ?_
        rw [norm_smul, Real.norm_of_nonneg (kern_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hB _) (kern_nonneg _ _)
    _ = B := by rw [integral_mul_const, integral_kern, one_mul]

lemma clm_moll {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (Λ : F →L[ℝ] F') (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Λ (moll n g z) = moll n (fun y => Λ (g y)) z := by
  rw [moll_apply, moll_apply, ← ContinuousLinearMap.integral_comp_comm Λ
    (integrable_kern_smul n g hg B hB z)]
  simp only [map_smul]

lemma moll_sub (n : ℕ) (g g' : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B)
    (hg' : AEStronglyMeasurable g' volume) (B' : ℝ) (hB' : ∀ z, ‖g' z‖ ≤ B') (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    moll n (fun y => g y - g' y) z = moll n g z - moll n g' z := by
  rw [moll_apply, moll_apply, moll_apply, ← integral_sub (integrable_kern_smul n g hg B hB z)
    (integrable_kern_smul n g' hg' B' hB' z)]
  simp only [smul_sub]

lemma le_moll (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (c : ℝ) (hc : ∀ z, c ≤ g z)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : c ≤ moll n g z := by
  rw [moll_apply]
  calc c = ∫ y, kern (d := d) n y * c := by rw [integral_mul_const, integral_kern, one_mul]
    _ ≤ ∫ y, kern n y • g (z - y) := by
        refine integral_mono ((integrable_kern n).mul_const c) (integrable_kern_smul n g hg B hB z)
          fun y => ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hc _) (kern_nonneg _ _)

lemma contDiff_moll (n : ℕ) (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : LocallyIntegrable g volume) : ContDiff ℝ ∞ (moll n g) :=
  (kern_hasCompactSupport n).contDiff_convolution_left _ (kern_contDiff n) hg

lemma locallyIntegrable_of_bdd (g : ℝ × EuclideanSpace ℝ (Fin d) → F)
    (hg : AEStronglyMeasurable g volume) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) :
    LocallyIntegrable g volume := by
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  exact Measure.integrableOn_of_bounded (M := B) hK.measure_lt_top.ne hg
    (ae_of_all _ hB)

end moll

end EthierKurtz.EX

end EXMollify_sec

-- ===== EXCoeff =====
section EXCoeff_sec

open MeasureTheory Filter Topology Metric
open scoped NNReal ENNReal Convolution ContDiff RealInnerProductSpace

namespace EthierKurtz.EX

variable {d : ℕ}

/-- extension of a time-dependent field to negative times -/
def extT {F : Type*} (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F) : ℝ × EuclideanSpace ℝ (Fin d) → F :=
  fun z => a (z.1.toNNReal, z.2)

/-- mollified field on `ℝ≥0 × ℝ^d` -/
noncomputable def mollC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F) : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F :=
  fun z => moll n (extT a) ((z.1 : ℝ), z.2)

section coeff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

lemma measurable_extT {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a) :
    Measurable (extT a) :=
  ha.comp (measurable_real_toNNReal.prodMap measurable_id)

lemma aesm_extT {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a) :
    AEStronglyMeasurable (extT a) volume :=
  (measurable_extT ha).aestronglyMeasurable

lemma isometry_coe_prod :
    Isometry (fun z : ℝ≥0 × EuclideanSpace ℝ (Fin d) => ((z.1 : ℝ), z.2)) :=
  Isometry.prodMap (fun _ _ => rfl) isometry_id

lemma contDiff_moll_extT (n : ℕ) {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) : ContDiff ℝ ∞ (moll n (extT a)) :=
  contDiff_moll n _ (locallyIntegrable_of_bdd _ (aesm_extT ha) B fun z => hB _)

lemma continuous_mollC (n : ℕ) {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) : Continuous (mollC n a) :=
  (contDiff_moll_extT n ha B hB).continuous.comp isometry_coe_prod.continuous

lemma locallyLipschitz_mollC (n : ℕ) {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) : LocallyLipschitz (mollC n a) := by
  have h1 : LocallyLipschitz (moll n (extT a)) :=
    ((contDiff_moll_extT n ha B hB).of_le (by simp)).locallyLipschitz
  exact h1.comp isometry_coe_prod.lipschitz.locallyLipschitz

lemma norm_mollC_le (n : ℕ) {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) (z) : ‖mollC n a z‖ ≤ B :=
  norm_moll_le n _ (aesm_extT ha) B (fun _ => hB _) _

lemma ae_tendsto_mollC {a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → F} (ha : Measurable a)
    (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B) :
    ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d), 0 ≤ z.1 →
      Tendsto (fun n => mollC n a (z.1.toNNReal, z.2)) atTop (𝓝 (a (z.1.toNNReal, z.2))) := by
  filter_upwards [ae_tendsto_moll (extT a) (locallyIntegrable_of_bdd _ (aesm_extT ha) B fun z => hB _)]
    with z hz hz0
  have e : ∀ n, mollC n a (z.1.toNNReal, z.2) = moll n (extT a) z := fun n => by
    simp only [mollC, Real.coe_toNNReal _ hz0]
  simp only [e]
  exact hz

end coeff

section clm

local notation "Ed" => EuclideanSpace ℝ (Fin d)

lemma moll_zero_fun {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (n : ℕ)
    (z : ℝ × Ed) : moll n (fun _ => (0 : F)) z = 0 := by
  rw [moll_apply]; simp

lemma mollC_symm {a : ℝ≥0 × Ed → Ed →L[ℝ] Ed} (ha : Measurable a) (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B)
    (hsym : ∀ z u v, ⟪a z u, v⟫ = ⟪u, a z v⟫) (n : ℕ) (z) (u v : Ed) :
    ⟪mollC n a z u, v⟫ = ⟪u, mollC n a z v⟫ := by
  let Λ : (Ed →L[ℝ] Ed) →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ Ed u) -
    (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ Ed v)
  have hΛ : ∀ A, Λ A = ⟪A u, v⟫ - ⟪u, A v⟫ := fun A => by
    simp [Λ, real_inner_comm]
  have h := clm_moll Λ n (extT a) (aesm_extT ha) B (fun _ => hB _) ((z.1 : ℝ), z.2)
  have h0 : (fun y => Λ (extT a y)) = fun _ => (0 : ℝ) := funext fun y => by
    rw [hΛ]; simp only [extT]; rw [hsym, sub_self]
  rw [h0, moll_zero_fun, hΛ] at h
  exact sub_eq_zero.mp h

lemma mollC_ell {a : ℝ≥0 × Ed → Ed →L[ℝ] Ed} (ha : Measurable a) (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B)
    (c : ℝ) (hell : ∀ z (θ : Ed), c * ‖θ‖ ^ 2 ≤ ⟪θ, a z θ⟫) (n : ℕ) (z) (θ : Ed) :
    c * ‖θ‖ ^ 2 ≤ ⟪θ, mollC n a z θ⟫ := by
  let Λ : (Ed →L[ℝ] Ed) →L[ℝ] ℝ := (innerSL ℝ θ).comp (ContinuousLinearMap.apply ℝ Ed θ)
  have hΛ : ∀ A, Λ A = ⟪θ, A θ⟫ := fun A => by simp [Λ]
  have h := clm_moll Λ n (extT a) (aesm_extT ha) B (fun _ => hB _) ((z.1 : ℝ), z.2)
  rw [hΛ] at h
  show c * ‖θ‖ ^ 2 ≤ ⟪θ, moll n (extT a) ((z.1 : ℝ), z.2) θ⟫
  rw [h]
  refine le_moll n _ ((Λ.continuous.measurable.comp (measurable_extT ha)).aestronglyMeasurable)
    (‖θ‖ * (B * ‖θ‖)) (fun y => ?_) _ (fun y => by rw [Function.comp_apply, hΛ]; exact hell _ _) _
  rw [Function.comp_apply, hΛ, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((extT a y).le_opNorm θ).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))

/-- the mollified reference field -/
noncomputable def mollRef (n : ℕ) (a₀ : ℝ≥0 → Ed →L[ℝ] Ed) : ℝ≥0 → Ed →L[ℝ] Ed :=
  fun t => mollC n (fun z : ℝ≥0 × Ed => a₀ z.1) (t, 0)

lemma mollC_indep_x (n : ℕ) (a₀ : ℝ≥0 → Ed →L[ℝ] Ed) (t : ℝ≥0) (x : Ed) :
    mollC n (fun z : ℝ≥0 × Ed => a₀ z.1) (t, x) = mollRef n a₀ t := by
  simp only [mollRef, mollC, moll_apply, extT, Prod.fst_sub]

lemma mollC_close {a : ℝ≥0 × Ed → Ed →L[ℝ] Ed} (ha : Measurable a) (B : ℝ) (hB : ∀ z, ‖a z‖ ≤ B)
    {a₀ : ℝ≥0 → Ed →L[ℝ] Ed} (ha₀ : Measurable a₀) (ε : ℝ)
    (hclose : ∀ t x, ‖a (t, x) - a₀ t‖ ≤ ε) (n : ℕ) (t : ℝ≥0) (x : Ed) :
    ‖mollC n a (t, x) - mollRef n a₀ t‖ ≤ ε := by
  have hB0 : ∀ t, ‖a₀ t‖ ≤ B + ε := fun t => by
    have h1 := hclose t 0
    have h2 := hB (t, 0)
    calc ‖a₀ t‖ = ‖a (t, 0) - (a (t, 0) - a₀ t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a (t, 0)‖ + ‖a (t, 0) - a₀ t‖ := norm_sub_le _ _
      _ ≤ B + ε := add_le_add h2 h1
  have hm₀ : Measurable (fun z : ℝ≥0 × Ed => a₀ z.1) := ha₀.comp measurable_fst
  rw [← mollC_indep_x n a₀ t x]
  show ‖moll n (extT a) ((t : ℝ), x) - moll n (extT fun z : ℝ≥0 × Ed => a₀ z.1) ((t : ℝ), x)‖ ≤ ε
  rw [← moll_sub n _ _ (aesm_extT ha) B (fun _ => hB _) (aesm_extT hm₀) (B + ε) (fun _ => hB0 _)]
  refine norm_moll_le n _ ((aesm_extT ha).sub (aesm_extT hm₀)) ε (fun y => ?_) _
  exact hclose _ _

lemma measurable_mollRef (n : ℕ) {a₀ : ℝ≥0 → Ed →L[ℝ] Ed} (ha₀ : Measurable a₀) (B : ℝ)
    (hB : ∀ t, ‖a₀ t‖ ≤ B) : Measurable (mollRef n a₀) := by
  have hc := continuous_mollC (a := fun z : ℝ≥0 × Ed => a₀ z.1) n (ha₀.comp measurable_fst) B
    (fun z => hB z.1)
  exact (hc.comp (continuous_id.prodMk continuous_const)).measurable

end clm

section gen

local notation "Ed" => EuclideanSpace ℝ (Fin d)

lemma continuous_diffOp_triple {f : Ed → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun q : Ed × (Ed →L[ℝ] Ed) × Ed =>
      diffusionOperator (fun _ => q.2.1) (fun _ => q.2.2) f q.1) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  have hD1c : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr le_top)).continuous_fderiv (by norm_num)
  simp only [diffusionOperator_const_eq hf2]
  refine Continuous.add (continuous_const.mul (continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun j _ => ?_)) ?_
  · refine Continuous.mul ?_ ?_
    · exact (PiLp.continuous_apply 2 _ i).comp
        ((continuous_fst.comp continuous_snd).clm_apply continuous_const)
    · exact ((hD2c.comp continuous_fst).clm_apply continuous_const).clm_apply continuous_const
  · exact (hD1c.comp continuous_fst).clm_apply (continuous_snd.comp continuous_snd)

lemma measurable_genG_real {f : Ed → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ≥0 × Ed → Ed →L[ℝ] Ed} {bb : ℝ≥0 × Ed → Ed} (ha : Measurable a) (hb : Measurable bb) :
    Measurable (fun p : ℝ × Ed => genG a bb f p.1.toNNReal p.2) := by
  have hm : Measurable (fun p : ℝ × Ed => (p.2, a (p.1.toNNReal, p.2), bb (p.1.toNNReal, p.2))) :=
    measurable_snd.prodMk ((measurable_extT ha).prodMk (measurable_extT hb))
  have h := (continuous_diffOp_triple hf).measurable.comp hm
  have e : (fun p : ℝ × Ed => genG a bb f p.1.toNNReal p.2) =
      (fun q : Ed × (Ed →L[ℝ] Ed) × Ed => diffusionOperator (fun _ => q.2.1) (fun _ => q.2.2) f q.1) ∘
        (fun p : ℝ × Ed => (p.2, a (p.1.toNNReal, p.2), bb (p.1.toNNReal, p.2))) := funext fun p => rfl
  rw [e]; exact h

lemma tendsto_genG {f : Ed → ℝ} (hf : ContDiff ℝ ∞ f)
    {a : ℝ≥0 × Ed → Ed →L[ℝ] Ed} {bb : ℝ≥0 × Ed → Ed}
    {an : ℕ → ℝ≥0 × Ed → Ed →L[ℝ] Ed} {bn : ℕ → ℝ≥0 × Ed → Ed} (τ : ℝ≥0) (x : Ed)
    (ha : Tendsto (fun n => an n (τ, x)) atTop (𝓝 (a (τ, x))))
    (hb : Tendsto (fun n => bn n (τ, x)) atTop (𝓝 (bb (τ, x)))) :
    Tendsto (fun n => genG (an n) (bn n) f τ x) atTop (𝓝 (genG a bb f τ x)) := by
  have hc := ((continuous_diffOp_triple hf).tendsto (x, a (τ, x), bb (τ, x))).comp
    (tendsto_const_nhds.prodMk_nhds (ha.prodMk_nhds hb))
  have e0 : genG a bb f τ x = diffusionOperator (fun _ => a (τ, x)) (fun _ => bb (τ, x)) f x := rfl
  have e1 : (fun n => genG (an n) (bn n) f τ x) = fun n =>
      diffusionOperator (fun _ => an n (τ, x)) (fun _ => bn n (τ, x)) f x := funext fun n => rfl
  rw [e0, e1]
  exact hc

end gen

end EthierKurtz.EX

end EXCoeff_sec

-- ===== EXKrylov =====
section EXKrylov_sec

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace EthierKurtz.EX

variable {d : ℕ}

/-- From the resolvent (Krylov) estimate to an estimate on a finite time interval. -/
lemma krylov_interval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hX : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (lam p C : ℝ) (hlam : 0 < lam) (hC : 0 ≤ C)
    (hKE : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∃ B : ℝ, ∀ z, |g z| ≤ B) →
      ENNReal.ofReal |∫ w, (∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(lam * t)) * g (t, X t.toNNReal w)) ∂P| ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume)
    (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Measurable g) (B : ℝ) (hg0 : ∀ z, 0 ≤ g z)
    (hgB : ∀ z, g z ≤ B) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hfin : eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞) :
    ∫ w, (∫ u in s..t, g (u, X u.toNNReal w)) ∂P ≤
      Real.exp (lam * t) * C *
        (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal := by
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc s t ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  set g' := S.indicator g with hg'
  have hg'm : Measurable g' := hg.indicator hSm
  have hg'0 : ∀ z, 0 ≤ g' z := fun z => Set.indicator_nonneg (fun z _ => hg0 z) z
  have hg'B : ∀ z, g' z ≤ B := fun z => by
    rw [hg']; by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hgB z
    · rw [Set.indicator_of_notMem hz]; exact le_trans (hg0 z) (hgB z)
  have hB0 : 0 ≤ B := le_trans (hg0 0) (hgB 0)
  have hKE' := hKE g' hg'm ⟨B, fun z => by rw [abs_of_nonneg (hg'0 z)]; exact hg'B z⟩
  -- the integrand on `Ω × ℝ`
  have hFm : Measurable (fun q : Ω × ℝ => Real.exp (-(lam * q.2)) * g' (q.2, X q.2.toNNReal q.1)) := by
    have h1 : Measurable (fun q : Ω × ℝ => X q.2.toNNReal q.1) :=
      hX.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
    exact (Real.continuous_exp.measurable.comp (measurable_snd.const_mul lam).neg).mul
      (hg'm.comp (measurable_snd.prodMk h1))
  have hexp : IntegrableOn (fun u : ℝ => B * Real.exp (-(lam * u))) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 hlam).const_mul B
    have e : (fun u : ℝ => B * Real.exp (-(lam * u))) = fun u => B * Real.exp (-lam * u) := by
      funext u; rw [neg_mul]
    rw [e]; exact this
  have hint_u : ∀ w, IntegrableOn (fun u => Real.exp (-(lam * u)) * g' (u, X u.toNNReal w)) (Ioi 0) := by
    intro w
    refine hexp.mono' ?_ (ae_of_all _ fun u => ?_)
    · exact (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg'0 _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hg'B _) (Real.exp_pos _).le
  -- pointwise comparison
  have hpt : ∀ w, Real.exp (-(lam * t)) * ∫ u in s..t, g (u, X u.toNNReal w) ≤
      ∫ u in Ioi 0, Real.exp (-(lam * u)) * g' (u, X u.toNNReal w) := by
    intro w
    have hgm_u : Measurable (fun u : ℝ => g (u, X u.toNNReal w)) :=
      hg.comp (measurable_id.prodMk ((hX.comp (measurable_id.real_toNNReal.prodMk measurable_const))))
    rw [intervalIntegral.integral_of_le hst, ← integral_const_mul]
    calc ∫ u in Ioc s t, Real.exp (-(lam * t)) * g (u, X u.toNNReal w)
        ≤ ∫ u in Ioc s t, Real.exp (-(lam * u)) * g' (u, X u.toNNReal w) := by
          refine setIntegral_mono_on ?_ ((hint_u w).mono_set ?_) measurableSet_Ioc fun u hu => ?_
          · refine Integrable.const_mul ?_ _
            refine Measure.integrableOn_of_bounded (M := B) (by simp) hgm_u.aestronglyMeasurable
              (ae_of_all _ fun u => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (hg0 _)]; exact hgB _
          · intro u hu; exact lt_of_le_of_lt hs hu.1
          · have hmem : (u, X u.toNNReal w) ∈ S := ⟨⟨hu.1.le, hu.2⟩, trivial⟩
            rw [hg', Set.indicator_of_mem hmem]
            refine mul_le_mul_of_nonneg_right ?_ (hg0 _)
            exact Real.exp_le_exp.mpr (by nlinarith [hu.2])
      _ ≤ ∫ u in Ioi 0, Real.exp (-(lam * u)) * g' (u, X u.toNNReal w) := by
          refine setIntegral_mono_set (hint_u w) (ae_of_all _ fun u => ?_) ?_
          · exact mul_nonneg (Real.exp_pos _).le (hg'0 _)
          · exact ae_of_all _ fun u hu => lt_of_le_of_lt hs hu.1
  -- integrability in `w`
  have hIm : StronglyMeasurable (fun w => ∫ u in Ioi 0, Real.exp (-(lam * u)) * g' (u, X u.toNNReal w)) :=
    hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))
  have hIint : Integrable (fun w => ∫ u in Ioi 0, Real.exp (-(lam * u)) * g' (u, X u.toNNReal w)) P := by
    refine Integrable.of_bound hIm.aestronglyMeasurable (∫ u in Ioi 0, B * Real.exp (-(lam * u)))
      (ae_of_all _ fun w => ?_)
    refine norm_integral_le_of_norm_le hexp (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg'0 _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (hg'B _) (Real.exp_pos _).le
  have hJm := measurable_time_integral X hX (fun u x => g (u, x)) hg s t hst
  have hJint : Integrable (fun w => ∫ u in s..t, g (u, X u.toNNReal w)) P := by
    refine Integrable.of_bound hJm.aestronglyMeasurable (B * (t - s)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact abs_time_integral_le _ B (fun u => by rw [abs_of_nonneg (hg0 _)]; exact hgB _) s t hst
  -- integrate
  have h1 : Real.exp (-(lam * t)) * ∫ w, (∫ u in s..t, g (u, X u.toNNReal w)) ∂P ≤
      ∫ w, (∫ u in Ioi 0, Real.exp (-(lam * u)) * g' (u, X u.toNNReal w)) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono (hJint.const_mul _) hIint hpt
  have h2 : ∫ w, (∫ u in Ioi 0, Real.exp (-(lam * u)) * g' (u, X u.toNNReal w)) ∂P ≤
      C * (eLpNorm g' (ENNReal.ofReal p) volume).toReal := by
    refine (le_abs_self _).trans ?_
    have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).mp hKE'
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at this
  have h3 := h1.trans h2
  have he : Real.exp (lam * t) * Real.exp (-(lam * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ∫ w, (∫ u in s..t, g (u, X u.toNNReal w)) ∂P
      = Real.exp (lam * t) * (Real.exp (-(lam * t)) * ∫ w, (∫ u in s..t, g (u, X u.toNNReal w)) ∂P) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ Real.exp (lam * t) * (C * (eLpNorm g' (ENNReal.ofReal p) volume).toReal) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = _ := by ring

end EthierKurtz.EX

end EXKrylov_sec

-- ===== EXOccup =====
section EXOccup_sec

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace EthierKurtz.EX

variable {d : ℕ}

section occ

variable {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
  (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
  (s t : ℝ)

/-- the space-time path map -/
def occMap (q : Ω' × ℝ) : ℝ × EuclideanSpace ℝ (Fin d) := (q.2, Y q.2.toNNReal q.1)

include hY in
lemma measurable_occMap : Measurable (occMap Y) :=
  measurable_snd.prodMk (hY.comp (measurable_snd.real_toNNReal.prodMk measurable_fst))

/-- the occupation measure of `Y` on `[s,t]` -/
noncomputable def occ : Measure (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (Q.prod (volume.restrict (Ioc s t))).map (occMap Y)

instance : IsFiniteMeasure (volume.restrict (Ioc s t)) :=
  isFiniteMeasure_restrict.mpr (by simp)

instance : IsFiniteMeasure (occ Q Y s t) := by
  unfold occ; infer_instance

include hY in
lemma occ_integral (hst : s ≤ t) (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hg : Measurable g)
    (B : ℝ) (hgB : ∀ z, |g z| ≤ B) :
    ∫ z, g z ∂(occ Q Y s t) = ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q := by
  unfold occ
  rw [integral_map (measurable_occMap Y hY).aemeasurable hg.aestronglyMeasurable]
  have hint : Integrable (fun q : Ω' × ℝ => g (occMap Y q)) (Q.prod (volume.restrict (Ioc s t))) :=
    Integrable.of_bound (hg.comp (measurable_occMap Y hY)).aestronglyMeasurable B
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hgB _)
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [occMap]
  rw [intervalIntegral.integral_of_le hst]

include hY in
lemma occ_open_le (hs : 0 ≤ s) (hst : s ≤ t) (p C1 : ℝ) (hp : 0 < p) (hC1 : 0 ≤ C1)
    (hKY : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q ≤
        C1 * (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal)
    (U : Set (ℝ × EuclideanSpace ℝ (Fin d))) (hU : IsOpen U) (hUf : volume U ≠ ∞) :
    occ Q Y s t U ≤ ENNReal.ofReal C1 * volume U ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hUp : eLpNorm (U.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) volume = volume U ^ (1 / p) := by
    rw [eLpNorm_indicator_const hU.measurableSet hp0 ENNReal.ofReal_ne_top, hpt]
    simp
  have hUpf : volume U ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hUf
  rw [hU.measure_eq_iSup_isCompact (occ Q Y s t)]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  obtain ⟨f, hf1, hf0, -, hf01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right_iff_subset.mpr hKU)
  have hfle : ∀ z, (Icc s t ×ˢ univ).indicator f z ≤ U.indicator (fun _ => (1 : ℝ)) z := by
    intro z
    by_cases hz : z ∈ U
    · rw [Set.indicator_of_mem hz]
      by_cases hz' : z ∈ Icc s t ×ˢ univ
      · rw [Set.indicator_of_mem hz']; exact (hf01 z).2
      · rw [Set.indicator_of_notMem hz']; norm_num
    · rw [Set.indicator_of_notMem hz]
      by_cases hz' : z ∈ Icc s t ×ˢ univ
      · rw [Set.indicator_of_mem hz', hf0 hz]; rfl
      · rw [Set.indicator_of_notMem hz']
  have hnorm : eLpNorm ((Icc s t ×ˢ univ).indicator f) (ENNReal.ofReal p) volume ≤ volume U ^ (1 / p) := by
    rw [← hUp]
    refine eLpNorm_mono fun z => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun z _ => (hf01 z).1) z),
      abs_of_nonneg (Set.indicator_nonneg (fun z _ => zero_le_one) z)]
    exact hfle z
  have hfin : eLpNorm ((Icc s t ×ˢ univ).indicator f) (ENNReal.ofReal p) volume ≠ ∞ :=
    ne_top_of_le_ne_top hUpf hnorm
  have hbound := hKY f f.continuous (fun z => (hf01 z).1) (fun z => (hf01 z).2) hfin
  have hfB : ∀ z, |f z| ≤ 1 := fun z => by rw [abs_of_nonneg (hf01 z).1]; exact (hf01 z).2
  have hocc := occ_integral Q Y hY s t hst f f.continuous.measurable 1 hfB
  have hfint : Integrable f (occ Q Y s t) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hfB z)
  calc occ Q Y s t K = ∫⁻ z, K.indicator 1 z ∂(occ Q Y s t) := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (f z) ∂(occ Q Y s t) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ K
        · rw [Set.indicator_of_mem hz, hf1 hz]; simp
        · rw [Set.indicator_of_notMem hz]; exact zero_le'
    _ = ENNReal.ofReal (∫ z, f z ∂(occ Q Y s t)) :=
        (ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ fun z => (hf01 z).1)).symm
    _ ≤ ENNReal.ofReal (C1 * (volume U ^ (1 / p)).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hocc]
        refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC1)
        exact ENNReal.toReal_mono hUpf hnorm
    _ = ENNReal.ofReal C1 * volume U ^ (1 / p) := by
        rw [ENNReal.ofReal_mul hC1, ENNReal.ofReal_toReal hUpf]

instance instOuterRegVolProd :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).OuterRegular := by
  show (volume.prod volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).OuterRegular
  infer_instance

include hY in
lemma occ_null (hs : 0 ≤ s) (hst : s ≤ t) (p C1 : ℝ) (hp : 0 < p) (hC1 : 0 ≤ C1)
    (hKY : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q ≤
        C1 * (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal)
    (N : Set (ℝ × EuclideanSpace ℝ (Fin d))) (hN : volume N = 0) :
    occ Q Y s t N = 0 := by
  by_contra hne
  have hpos : 0 < (occ Q Y s t N).toReal :=
    ENNReal.toReal_pos hne (measure_ne_top _ _)
  set v := (occ Q Y s t N).toReal with hv
  set r : ℝ := v / (2 * (C1 + 1)) with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨U, hNU, hUo, hUlt⟩ := Set.exists_isOpen_lt_of_lt N (ENNReal.ofReal (r ^ p))
    (by rw [hN]; exact ENNReal.ofReal_pos.mpr (by positivity))
  have hUf : volume U ≠ ∞ := ne_top_of_lt hUlt
  have h1 := occ_open_le Q Y hY s t hs hst p C1 hp hC1 hKY U hUo hUf
  have h2 : volume U ^ (1 / p) ≤ ENNReal.ofReal r := by
    calc volume U ^ (1 / p) ≤ ENNReal.ofReal (r ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hUlt.le (by positivity)
      _ = ENNReal.ofReal r := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_mul hr0.le,
            mul_one_div_cancel hp.ne', Real.rpow_one]
  have h3 : occ Q Y s t N ≤ ENNReal.ofReal (C1 * r) := by
    calc occ Q Y s t N ≤ occ Q Y s t U := measure_mono hNU
      _ ≤ ENNReal.ofReal C1 * volume U ^ (1 / p) := h1
      _ ≤ ENNReal.ofReal C1 * ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal (C1 * r) := (ENNReal.ofReal_mul hC1).symm
  have h4 : v ≤ C1 * r := by
    rw [hv]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h3
  have h5 : C1 * r < v := by
    rw [hr, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

include hY in
/-- almost every space-time point visited by `Y` avoids a Lebesgue-null set -/
lemma ae_occ_notMem (hs : 0 ≤ s) (hst : s ≤ t) (p C1 : ℝ) (hp : 0 < p) (hC1 : 0 ≤ C1)
    (hKY : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in s..t, g (u, Y u.toNNReal w)) ∂Q ≤
        C1 * (eLpNorm ((Icc s t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal)
    (P : ℝ × EuclideanSpace ℝ (Fin d) → Prop) (hP : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ q ∂(Q.prod (volume.restrict (Ioc s t))), P (occMap Y q) := by
  rw [ae_iff] at hP ⊢
  set N := {z | ¬ P z}
  have hT := occ_null Q Y hY s t hs hst p C1 hp hC1 hKY (toMeasurable volume N)
    (by rw [measure_toMeasurable]; exact hP)
  unfold occ at hT
  rw [Measure.map_apply (measurable_occMap Y hY) (measurableSet_toMeasurable _ _)] at hT
  exact measure_mono_null (fun q hq => subset_toMeasurable volume N hq) hT

end occ

end EthierKurtz.EX

end EXOccup_sec

-- ===== EXGlob =====
section EXGlob_sec

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace EthierKurtz.EX

variable {d : ℕ}

lemma time_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hZ : Measurable (fun z : ℝ≥0 × Ω => Z z.1 z.2))
    (Γ1 Γ2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (h1m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Γ1 p.1 p.2))
    (h2m : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Γ2 p.1 p.2)) (CG : ℝ)
    (h1b : ∀ u x, |Γ1 u x| ≤ CG) (h2b : ∀ u x, |Γ2 u x| ≤ CG)
    (H : Ω → ℝ) (hHm : Measurable H) (CH : ℝ) (hCH : 0 ≤ CH) (hHb : ∀ w, |H w| ≤ CH) (s t : ℝ)
    (hst : s ≤ t) :
    |∫ w, (∫ u in s..t, Γ1 u (Z u.toNNReal w)) * H w ∂P -
        ∫ w, (∫ u in s..t, Γ2 u (Z u.toNNReal w)) * H w ∂P| ≤
      CH * ∫ w, (∫ u in s..t, |Γ1 u (Z u.toNNReal w) - Γ2 u (Z u.toNNReal w)|) ∂P := by
  have hCG : 0 ≤ CG := le_trans (abs_nonneg _) (h1b 0 0)
  have hZu : ∀ w, Measurable (fun u : ℝ => Z u.toNNReal w) := fun w =>
    hZ.comp (measurable_id.real_toNNReal.prodMk measurable_const)
  have hii : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Γ p.1 p.2) → (∀ u x, |Γ u x| ≤ CG) →
      ∀ w, IntervalIntegrable (fun u => Γ u (Z u.toNNReal w)) volume s t := by
    intro Γ hΓ hΓb w
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 ?_
    exact Measure.integrableOn_of_bounded (M := CG) (by simp)
      ((hΓ.comp (measurable_id.prodMk (hZu w))).aestronglyMeasurable)
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hΓb _ _)
  have hInt : ∀ (Γ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Γ p.1 p.2) → (∀ u x, |Γ u x| ≤ CG) →
      Integrable (fun w => (∫ u in s..t, Γ u (Z u.toNNReal w)) * H w) P := by
    intro Γ hΓ hΓb
    refine Integrable.of_bound ((measurable_time_integral Z hZ Γ hΓ s t hst).aestronglyMeasurable.mul
      hHm.aestronglyMeasurable) (CG * (t - s) * CH) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_time_integral_le _ CG (fun u => hΓb _ _) s t hst) (hHb w) (abs_nonneg _)
      (mul_nonneg hCG (sub_nonneg.mpr hst))
  have hdm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => |Γ1 p.1 p.2 - Γ2 p.1 p.2|) :=
    (h1m.sub h2m).abs
  have hdb : ∀ u x, |(fun u x => |Γ1 u x - Γ2 u x|) u x| ≤ CG + CG := fun u x => by
    simp only [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (h1b u x) (h2b u x))
  have hAint : Integrable (fun w => ∫ u in s..t, |Γ1 u (Z u.toNNReal w) - Γ2 u (Z u.toNNReal w)|) P := by
    refine Integrable.of_bound (measurable_time_integral Z hZ (fun u x => |Γ1 u x - Γ2 u x|) hdm s t
      hst).aestronglyMeasurable ((CG + CG) * (t - s)) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    exact abs_time_integral_le _ (CG + CG) (fun u => hdb _ _) s t hst
  rw [← integral_sub (hInt Γ1 h1m h1b) (hInt Γ2 h2m h2b), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _)
    (hAint.const_mul CH) (ae_of_all _ fun w => ?_))
  simp only
  rw [← sub_mul, ← intervalIntegral.integral_sub (hii Γ1 h1m h1b w) (hii Γ2 h2m h2b w), abs_mul, mul_comm]
  exact mul_le_mul (hHb w) (intervalIntegral.abs_integral_le_integral_abs hst) (abs_nonneg _) hCH

lemma ae_snd_mem_Ioc {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [SFinite Q] (s t : ℝ) :
    ∀ᵐ q ∂(Q.prod (volume.restrict (Ioc s t))), q.2 ∈ Ioc s t := by
  show ∀ᵐ q ∂(Q.prod (volume.restrict (Ioc s t))), q ∈ Prod.snd ⁻¹' Ioc s t
  exact (Measure.ae_prod_mem_iff_ae_ae_mem (measurable_snd measurableSet_Ioc)).mpr
    (ae_of_all _ fun w => ae_restrict_mem measurableSet_Ioc)

/-- Identification of the limit: the martingale-problem functional passes to the limit when the
generators converge in `L^p` on `[s,t] × ℝ^d` and a Krylov estimate holds uniformly. -/
lemma mp_limit {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ωs n → EuclideanSpace ℝ (Fin d))
    (hX : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => X n z.1 z.2))
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) (hY : Measurable (fun z : ℝ≥0 × Ω' => Y z.1 z.2))
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0) (F : (Fin k → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ),
      Tendsto (fun n => ∫ w, F (fun i => X n (t i) w) ∂P n) atTop
        (𝓝 (∫ w, F (fun i => Y (t i) w) ∂Q)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (Cf : ℝ) (hfb : ∀ x, |f x| ≤ Cf)
    (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (Gn : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGnm : ∀ n, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Gn n p.1 p.2))
    (hGnc : ∀ n u, Continuous (Gn n u)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (hGnb : ∀ n u x, |Gn n u x| ≤ CG)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (r : Fin k → ℝ≥0)
    (hh : Fin k → EuclideanSpace ℝ (Fin d) →ᵇ ℝ)
    (hMP : ∀ n, ∫ w, (f (X n t w) - f (X n s w) -
        ∫ u in (s : ℝ)..(t : ℝ), Gn n u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n = 0)
    (p C1 : ℝ) (hp : 1 ≤ p) (hC1 : 0 ≤ C1)
    (hKX : ∀ n (g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (B : ℝ), Measurable g → (∀ z, 0 ≤ g z) →
      (∀ z, g z ≤ B) →
      eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), g (u, X n u.toNNReal w)) ∂P n ≤
        C1 * (eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator g) (ENNReal.ofReal p) volume).toReal)
    (hfin : ∀ n, eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume ≠ ∞)
    (hLp : Tendsto (fun n => eLpNorm ((Icc (s : ℝ) t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume) atTop (𝓝 0))
    (hae : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))), 0 ≤ z.1 →
      Tendsto (fun n => Gn n z.1 z.2) atTop (𝓝 (G z.1 z.2))) :
    ∫ w, (f (Y t w) - f (Y s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) *
      ∏ i, hh i (Y (r i) w) ∂Q = 0 := by
  have hst' : (s : ℝ) ≤ t := hst
  have hs0 : (0 : ℝ) ≤ s := s.2
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc (s : ℝ) t ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hCG : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  set CH : ℝ := ∏ i, ‖hh i‖ with hCH
  have hCH0 : 0 ≤ CH := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hHb : ∀ x : Fin k → EuclideanSpace ℝ (Fin d), |∏ i, hh i (x i)| ≤ CH := by
    intro x
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
      rw [← Real.norm_eq_abs]; exact (hh i).norm_coe_le_norm _
  have hHmX : ∀ n, Measurable (fun w => ∏ i, hh i (X n (r i) w)) := fun n =>
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp ((hX n).comp (measurable_const.prodMk measurable_id))
  have hHmY : Measurable (fun w => ∏ i, hh i (Y (r i) w)) :=
    Finset.measurable_prod _ fun i _ =>
      (hh i).continuous.measurable.comp (hY.comp (measurable_const.prodMk measurable_id))
  -- `L^p` errors
  set D : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n z => |Gn n z.1 z.2 - G z.1 z.2| with hD
  have hDm : ∀ n, Measurable (D n) := fun n => ((hGnm n).sub hGm).abs
  set δ : ℕ → ℝ := fun n => (eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume).toReal with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp
    rw [ENNReal.toReal_zero] at this
    exact this
  have hδnn : ∀ n, 0 ≤ δ n := fun n => ENNReal.toReal_nonneg
  -- Step A: Krylov estimate for the limit
  have hKY : ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Continuous g → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ 1) →
      eLpNorm (S.indicator g) (ENNReal.ofReal p) volume ≠ ∞ →
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), g (u, Y u.toNNReal w)) ∂Q ≤
        C1 * (eLpNorm (S.indicator g) (ENNReal.ofReal p) volume).toReal := by
    intro g hg hg0 hg1 hgf
    have hT := tendsto_time_integral P X hX Q Y hY hfdd (fun u x => g (u, x)) hg.measurable
      (fun u => hg.comp (continuous_const.prodMk continuous_id)) 1
      (fun u x => by rw [abs_of_nonneg (hg0 _)]; exact hg1 _) 0 Fin.elim0 (fun i => i.elim0) s t hst'
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hT
    exact le_of_tendsto' hT fun n => hKX n g 1 hg.measurable hg0 hg1 hgf
  -- Step B: the error along the limit process
  set ρ := Q.prod (volume.restrict (Ioc (s : ℝ) t)) with hρ
  set e : ℕ → ℝ := fun m => ∫ w, (∫ u in (s : ℝ)..(t : ℝ),
    |Gn m u (Y u.toNNReal w) - G u (Y u.toNNReal w)|) ∂Q with he
  have he_eq : ∀ m, e m = ∫ q, D m (occMap Y q) ∂ρ := by
    intro m
    have h1 := occ_integral Q Y hY s t hst' (D m) (hDm m) (CG + CG) (fun z => by
      simp only [hD, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hGnb _ _ _) (hGb _ _)))
    show ∫ w, (∫ u in (s : ℝ)..(t : ℝ), D m (u, Y u.toNNReal w)) ∂Q = _
    rw [← h1]
    unfold occ
    rw [integral_map (measurable_occMap Y hY).aemeasurable (hDm m).aestronglyMeasurable]
  have he0 : Tendsto e atTop (𝓝 0) := by
    rw [show e = fun m => ∫ q, D m (occMap Y q) ∂ρ from funext he_eq]
    have hae' := ae_occ_notMem Q Y hY s t hs0 hst' p C1 hp0 hC1 hKY _ hae
    rw [show (0 : ℝ) = ∫ q, (0 : ℝ) ∂ρ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => CG + CG)
      (fun m => ((hDm m).comp (measurable_occMap Y hY)).aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun q => ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add (hGnb _ _ _) (hGb _ _))
    · filter_upwards [hae', ae_snd_mem_Ioc Q s t] with q hq hq2
      have hconv := hq (by simp only [occMap]; exact le_trans hs0 hq2.1.le)
      have := (hconv.sub_const (G (occMap Y q).1 (occMap Y q).2)).abs
      simpa using this
  -- Step C: comparison along the approximations
  have hstep : ∀ m, |∫ w, f (Y t w) * ∏ i, hh i (Y (r i) w) ∂Q -
      ∫ w, f (Y s w) * ∏ i, hh i (Y (r i) w) ∂Q -
      ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q| ≤
        CH * C1 * δ m := by
    intro m
    have hlim := ((tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh t).sub
      (tendsto_point_term P X Q Y hfdd f hf Cf hfb k r hh s)).sub
      (tendsto_time_integral P X hX Q Y hY hfdd (Gn m) (hGnm m) (hGnc m) CG (hGnb m) k r hh s t hst')
    have hbound : ∀ n, |∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
        ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n| ≤
          CH * C1 * (δ n + δ m) := by
      intro n
      have hsplit := mp_integral_split (P n) (X n) (hX n) (Gn n) (hGnm n) CG (hGnb n) f hf Cf hfb
        s t hst k r hh
      rw [hMP n] at hsplit
      have e : ∫ w, f (X n t w) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, f (X n s w) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n =
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn n u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (X n u.toNNReal w)) * ∏ i, hh i (X n (r i) w) ∂P n := by
        linarith
      rw [e]
      refine (time_integral_sub_le (P n) (X n) (hX n) (Gn n) (Gn m) (hGnm n) (hGnm m) CG (hGnb n)
        (hGnb m) _ (hHmX n) CH hCH0 (fun w => hHb _) s t hst').trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCH0
      set g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z => |Gn n z.1 z.2 - Gn m z.1 z.2| with hg
      have hgm : Measurable g := ((hGnm n).sub (hGnm m)).abs
      have hle : eLpNorm (S.indicator g) (ENNReal.ofReal p) volume ≤
          eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume +
            eLpNorm (S.indicator (D m)) (ENNReal.ofReal p) volume := by
        refine le_trans (eLpNorm_mono (g := S.indicator (D n) + S.indicator (D m)) fun z => ?_)
          (eLpNorm_add_le ((hDm n).indicator hSm).aestronglyMeasurable
            ((hDm m).indicator hSm).aestronglyMeasurable hp1)
        by_cases hz : z ∈ S
        · rw [Pi.add_apply, Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
            abs_of_nonneg (a := D n z + D m z) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
          show |Gn n z.1 z.2 - Gn m z.1 z.2| ≤ |Gn n z.1 z.2 - G z.1 z.2| + |Gn m z.1 z.2 - G z.1 z.2|
          calc |Gn n z.1 z.2 - Gn m z.1 z.2|
              = |(Gn n z.1 z.2 - G z.1 z.2) - (Gn m z.1 z.2 - G z.1 z.2)| := by ring_nf
            _ ≤ |Gn n z.1 z.2 - G z.1 z.2| + |Gn m z.1 z.2 - G z.1 z.2| := abs_sub _ _
        · simp [Set.indicator_of_notMem hz]
      have hsum_fin : eLpNorm (S.indicator (D n)) (ENNReal.ofReal p) volume +
          eLpNorm (S.indicator (D m)) (ENNReal.ofReal p) volume ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨hfin n, hfin m⟩
      have hgf : eLpNorm (S.indicator g) (ENNReal.ofReal p) volume ≠ ∞ :=
        ne_top_of_le_ne_top hsum_fin hle
      have hK := hKX n g (CG + CG) hgm (fun z => abs_nonneg _)
        (fun z => (abs_sub _ _).trans (add_le_add (le_trans (le_abs_self _) (by
          rw [abs_abs]; exact hGnb _ _ _)) (hGnb _ _ _))) hgf
      refine hK.trans (mul_le_mul_of_nonneg_left ?_ hC1)
      have := ENNReal.toReal_mono hsum_fin hle
      rwa [ENNReal.toReal_add (hfin n) (hfin m)] at this
    have hB : Tendsto (fun n => CH * C1 * (δ n + δ m)) atTop (𝓝 (CH * C1 * (0 + δ m))) :=
      (hδ0.add_const (δ m)).const_mul (CH * C1)
    rw [zero_add] at hB
    exact le_of_tendsto_of_tendsto' hlim.abs hB hbound
  -- Step D: conclusion
  have hsplitY := mp_integral_split Q Y hY G hGm CG hGb f hf Cf hfb s t hst k r hh
  have hfinal : ∀ m, |∫ w, (f (Y t w) - f (Y s w) - ∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) *
      ∏ i, hh i (Y (r i) w) ∂Q| ≤ CH * C1 * δ m + CH * e m := by
    intro m
    rw [hsplitY]
    have h2 := time_integral_sub_le Q Y hY (Gn m) G (hGnm m) hGm CG (hGnb m) hGb _ hHmY CH hCH0
      (fun w => hHb _) s t hst'
    calc _ = |(∫ w, f (Y t w) * ∏ i, hh i (Y (r i) w) ∂Q -
          ∫ w, f (Y s w) * ∏ i, hh i (Y (r i) w) ∂Q -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q) +
          (∫ w, (∫ u in (s : ℝ)..(t : ℝ), Gn m u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q -
          ∫ w, (∫ u in (s : ℝ)..(t : ℝ), G u (Y u.toNNReal w)) * ∏ i, hh i (Y (r i) w) ∂Q)| := by
          ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hstep m) h2)
  have hR : Tendsto (fun m => CH * C1 * δ m + CH * e m) atTop (𝓝 (CH * C1 * 0 + CH * 0)) :=
    (hδ0.const_mul _).add (he0.const_mul _)
  simp only [mul_zero, add_zero] at hR
  have := ge_of_tendsto' hR hfinal
  exact abs_nonpos_iff.mp this

/-- local `L^p` convergence from a.e. convergence with uniform bounds and common compact support -/
lemma lp_tendsto (G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => G p.1 p.2))
    (Gn : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hGnm : ∀ n, Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) => Gn n p.1 p.2)) (CG : ℝ)
    (hGb : ∀ u x, |G u x| ≤ CG) (hGnb : ∀ n u x, |Gn n u x| ≤ CG)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hGK : ∀ u x, x ∉ K → G u x = 0) (hGnK : ∀ n u x, x ∉ K → Gn n u x = 0)
    (s t : ℝ) (hs : 0 ≤ s) (p : ℝ) (hp : 0 < p)
    (hae : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))), 0 ≤ z.1 →
      Tendsto (fun n => Gn n z.1 z.2) atTop (𝓝 (G z.1 z.2))) :
    (∀ n, eLpNorm ((Icc s t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume ≠ ∞) ∧
    Tendsto (fun n => eLpNorm ((Icc s t ×ˢ univ).indicator
      (fun z => |Gn n z.1 z.2 - G z.1 z.2|)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  set S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc s t ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
  set Bx : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc s t ×ˢ K with hBx
  have hBc : IsCompact Bx := isCompact_Icc.prod hK
  have hBm : MeasurableSet Bx := hBc.measurableSet
  have hBf : volume Bx ≠ ∞ := hBc.measure_lt_top.ne
  have hCG : 0 ≤ CG := le_trans (abs_nonneg _) (hGb 0 0)
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hpt : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  set D : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun n z => |Gn n z.1 z.2 - G z.1 z.2| with hD
  have hDm' : ∀ n, Measurable (D n) := fun n => ((hGnm n).sub hGm).abs
  have hDle : ∀ n z, ‖S.indicator (D n) z‖ ≤ ‖Bx.indicator (fun _ => CG + CG) z‖ := by
    intro n z
    by_cases hzS : z ∈ S
    · by_cases hzK : z.2 ∈ K
      · have hzB : z ∈ Bx := ⟨hzS.1, hzK⟩
        rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzB, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_abs, abs_of_nonneg (a := CG + CG) (by linarith)]
        exact (abs_sub _ _).trans (add_le_add (hGnb _ _ _) (hGb _ _))
      · rw [Set.indicator_of_mem hzS]
        simp only [hD, hGnK n _ _ hzK, hGK _ _ hzK, sub_self, abs_zero, norm_zero]
        exact norm_nonneg _
    · rw [Set.indicator_of_notMem hzS, norm_zero]; exact norm_nonneg _
  have hfinB : eLpNorm (Bx.indicator fun _ => CG + CG) (ENNReal.ofReal p) volume ≠ ∞ := by
    rw [eLpNorm_indicator_const hBm hp0 ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hpt]; positivity) hBf)
  refine ⟨fun n => ne_top_of_le_ne_top hfinB (eLpNorm_mono (hDle n)), ?_⟩
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top, hpt]
  have hzero : (0 : ℝ≥0∞) = (∫⁻ z : ℝ × EuclideanSpace ℝ (Fin d), (0 : ℝ≥0∞)) ^ (1 / p) := by
    rw [lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity)]
  rw [hzero]
  refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
  refine tendsto_lintegral_of_dominated_convergence
    (fun z => ‖Bx.indicator (fun _ => CG + CG) z‖ₑ ^ p) (fun n => ?_) (fun n => ?_) ?_ ?_
  · exact (((hDm' n).indicator hSm).enorm).pow_const _
  · refine ae_of_all _ fun z => ENNReal.rpow_le_rpow ?_ hp.le
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hDle n z)
  · have e : (fun z => ‖Bx.indicator (fun _ => CG + CG) z‖ₑ ^ p) =
        Bx.indicator (fun _ => ‖CG + CG‖ₑ ^ p) := by
      funext z
      by_cases hz : z ∈ Bx
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, enorm_zero,
          ENNReal.zero_rpow_of_pos hp]
    rw [e, lintegral_indicator_const hBm]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le enorm_ne_top) hBf
  · filter_upwards [hae] with z hz
    by_cases hzS : z ∈ S
    · simp only [Set.indicator_of_mem hzS]
      have h1 : Tendsto (fun n => D n z) atTop (𝓝 0) := by
        have := ((hz (le_trans hs hzS.1.1)).sub_const (G z.1 z.2)).abs
        simpa using this
      have h2 := (continuous_enorm.tendsto (0 : ℝ)).comp h1
      have h3 := (ENNReal.continuous_rpow_const (y := p)).tendsto _ |>.comp h2
      simp only [enorm_zero, ENNReal.zero_rpow_of_pos hp] at h3
      exact h3
    · simp only [Set.indicator_of_notMem hzS, enorm_zero, ENNReal.zero_rpow_of_pos hp]
      exact tendsto_const_nhds

end EthierKurtz.EX

end EXGlob_sec

-- ===== EXEglob =====
section EXEglob_sec

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff RealInnerProductSpace

namespace EthierKurtz.EX

theorem eglob_main (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Measurable a → Measurable b →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ)) →
      (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
      (∃ a₀ : ℝ≥0 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Measurable a₀ ∧ ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖a (t, x) - a₀ t‖ ≤ ε) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion a b μ P X := by
  obtain ⟨ε, hε, p, hp, lam, hlam, C, hC0, hKE⟩ := EthierKurtz.tid_krylov_estimate d c M hc
  refine ⟨ε, hε, ?_⟩
  intro a b ha hb hsym hell hbd ha₀ μ hμ
  obtain ⟨a₀, ha₀m, ha₀c⟩ := ha₀
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (hbd (0, 0)).1
  have haB : ∀ z, ‖a z‖ ≤ M := fun z => (hbd z).1
  have hbB : ∀ z, ‖b z‖ ≤ M := fun z => (hbd z).2
  have ha₀B : ∀ t, ‖a₀ t‖ ≤ M + ε := fun t => by
    calc ‖a₀ t‖ = ‖a (t, 0) - (a (t, 0) - a₀ t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a (t, 0)‖ + ‖a (t, 0) - a₀ t‖ := norm_sub_le _ _
      _ ≤ M + ε := add_le_add (haB _) (ha₀c _ _)
  obtain ⟨K, hK0, hS⟩ := EthierKurtz.ex_smooth_exists d c M hc hM
  -- mollified coefficients
  have hanc : ∀ n, Continuous (mollC n a) := fun n => continuous_mollC n ha M haB
  have hbnc : ∀ n, Continuous (mollC n b) := fun n => continuous_mollC n hb M hbB
  have hanL : ∀ n, LocallyLipschitz (mollC n a) := fun n => locallyLipschitz_mollC n ha M haB
  have hansym : ∀ n z u v, inner ℝ (mollC n a z u) v = inner ℝ u (mollC n a z v) :=
    fun n z u v => mollC_symm ha M haB hsym n z u v
  have hanell : ∀ n z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (mollC n a z θ) :=
    fun n z θ => mollC_ell ha M haB c hell n z θ
  have hbdn : ∀ n z, ‖mollC n a z‖ ≤ M ∧ ‖mollC n b z‖ ≤ M := fun n z =>
    ⟨norm_mollC_le n ha M haB z, norm_mollC_le n hb M hbB z⟩
  have hclose : ∀ n, ∃ a₀' : ℝ≥0 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Measurable a₀' ∧ ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖mollC n a (t, x) - a₀' t‖ ≤ ε :=
    fun n => ⟨mollRef n a₀, measurable_mollRef n ha₀m (M + ε) ha₀B,
      fun t x => mollC_close ha M haB ha₀m ε ha₀c n t x⟩
  choose Ωs ms Ps hPs Xs hXc hXsol hXmom using fun n =>
    hS (mollC n a) (mollC n b) (hanL n) (hbnc n) (hansym n) (hanell n) (hbdn n) μ hμ
  letI : ∀ n, MeasurableSpace (Ωs n) := ms
  haveI : ∀ n, IsProbabilityMeasure (Ps n) := hPs
  have hXm : ∀ n, Measurable (fun z : ℝ≥0 × Ωs n => Xs n z.1 z.2) := fun n => (hXsol n).1
  obtain ⟨φ, hφ, Ω', m', Q, hQ, Y, hYm, hYc, -, hfdd⟩ :=
    EthierKurtz.ex_compactness Ωs Ps Xs hXm μ (fun n => (hXsol n).2.1) K hK0 hXmom
  letI : MeasurableSpace Ω' := m'
  refine ⟨Ω', m', Q, hQ, Y, hYc, hYm, ?_, ?_⟩
  · exact map_eq_of_fdd Ps Xs (fun n => (hXm n).comp (measurable_const.prodMk measurable_id)) Q Y
      (hYm.comp (measurable_const.prodMk measurable_id)) μ (fun n => (hXsol n).2.1) φ hfdd
  · intro f hf hfc s t hst k r hr hh
    obtain ⟨CG, hCG0, hCG⟩ := genG_bound hf hfc hM
    obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
    have hfb : ∀ x, |f x| ≤ Cf := fun x => by rw [← Real.norm_eq_abs]; exact hCf x
    have hp1 : 1 ≤ p := by
      have : (1 : ℝ) ≤ ((d : ℝ) + 2) / 2 := by
        have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith
      linarith
    set Gn : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun j u x =>
      genG (mollC (φ j) a) (mollC (φ j) b) f u.toNNReal x with hGn
    have hGnc' : ∀ j, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) => Gn j q.1 q.2) := fun j =>
      continuous_genG_real hf (hanc (φ j)) (hbnc (φ j))
    have hGnc : ∀ j u, Continuous (Gn j u) := fun j u =>
      ((hGnc' j).comp (continuous_const.prodMk continuous_id)).congr fun x => rfl
    -- a.e. convergence of the generators
    have hae : ∀ᵐ z ∂(volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))), 0 ≤ z.1 →
        Tendsto (fun j => Gn j z.1 z.2) atTop (𝓝 (genG a b f z.1.toNNReal z.2)) := by
      filter_upwards [ae_tendsto_mollC ha M haB, ae_tendsto_mollC hb M hbB] with z hza hzb hz0
      exact tendsto_genG hf (an := fun j => mollC (φ j) a) (bn := fun j => mollC (φ j) b)
        z.1.toNNReal z.2 ((hza hz0).comp hφ.tendsto_atTop) ((hzb hz0).comp hφ.tendsto_atTop)
    have hGm := measurable_genG_real hf ha hb (f := f)
    obtain ⟨hfin, hLp⟩ := lp_tendsto (fun u x => genG a b f u.toNNReal x) hGm Gn
      (fun j => (hGnc' j).measurable) CG (fun u x => hCG a b haB hbB _ _)
      (fun j u x => hCG _ _ (fun z => (hbdn (φ j) z).1) (fun z => (hbdn (φ j) z).2) _ _)
      (tsupport f) hfc (fun u x hx => genG_eq_zero_of_notMem hf a b _ x hx)
      (fun j u x hx => genG_eq_zero_of_notMem hf _ _ _ x hx) s t s.2 p (by linarith) hae
    have hKE' : ∀ n, ∀ g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable g → (∃ B : ℝ, ∀ z, |g z| ≤ B) →
        ENNReal.ofReal |∫ w, (∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(lam * t)) * g (t, Xs n t.toNNReal w)) ∂Ps n| ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := fun n =>
      hKE (mollC n a) (mollC n b) (hanc n).measurable (hbnc n).measurable (hansym n) (hanell n)
        (hbdn n) (hclose n) μ hμ (Ωs n) (ms n) (Ps n) (hPs n) (Xs n) (hXc n) (hXsol n)
    have := mp_limit (fun j => Ps (φ j)) (fun j => Xs (φ j)) (fun j => hXm (φ j)) Q Y hYm hfdd f
      hf.continuous Cf hfb (fun u x => genG a b f u.toNNReal x) hGm Gn (fun j => (hGnc' j).measurable)
      hGnc CG
      (fun u x => hCG a b haB hbB _ _)
      (fun j u x => hCG _ _ (fun z => (hbdn (φ j) z).1) (fun z => (hbdn (φ j) z).2) _ _)
      s t hst k r hh (fun j => (hXsol (φ j)).2.2 f hf hfc s t hst k r hr hh)
      p (Real.exp (lam * t) * C) hp1 (by positivity)
      (fun j g B hgm hg0 hgB hgf => krylov_interval (Ps (φ j)) (Xs (φ j)) (hXm (φ j)) lam p C hlam hC0
        (hKE' (φ j)) g hgm B hg0 hgB s t s.2 hst hgf) hfin hLp hae
    exact this

end EthierKurtz.EX

end EXEglob_sec

-- ===== main =====
open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem solution (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Measurable a → Measurable b →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ)) →
      (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
      (∃ a₀ : ℝ≥0 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Measurable a₀ ∧ ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖a (t, x) - a₀ t‖ ≤ ε) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            EthierKurtz.SolvesTimeInhomogeneousDiffusion a b μ P X :=
  EthierKurtz.EX.eglob_main d c M hc
