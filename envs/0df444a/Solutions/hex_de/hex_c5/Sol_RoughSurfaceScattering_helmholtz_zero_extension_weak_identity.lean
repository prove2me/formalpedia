-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_zero_extension_weak_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:08:07.415801+00:00
-- url     : https://prove2.me/submissions/945f40fa-8455-4427-ac9e-b1c558a38d91

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_c5.hex_8b.Thm_RoughSurfaceScattering_slab_green_identity

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace HWIF

lemma c1 : Continuous fun x : R2 => x 1 := by fun_prop

/-- extension by zero below `x₂ = c` of a function continuous on the slab with zero limits -/
lemma ext_cont (c d : ℝ) (u : R2 → ℂ) (hu : ContinuousOn u {x | c < x 1 ∧ x 1 < d})
    (hlim : ∀ t : ℝ, Tendsto u (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ContinuousOn (fun x : R2 => if c < x 1 then u x else 0) {x | x 1 < d} := by
  set S : Set R2 := {x | c < x 1 ∧ x 1 < d} with hS
  set w : R2 → ℂ := fun x => if c < x 1 then u x else 0 with hw
  have hSo : IsOpen S := (isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)
  intro x hx
  have hxd : x 1 < d := hx
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy c (x 1) with hlt | heq | hgt
  · have hxS : x ∈ S := ⟨hlt, hxd⟩
    have hvc : ContinuousAt u x := hu.continuousAt (hSo.mem_nhds hxS)
    refine hvc.congr ?_
    filter_upwards [(isOpen_lt continuous_const c1).mem_nhds hlt] with y hy
    simp only [hw, if_pos (show c < y 1 from hy)]
  · have hxpt : x = pt (x 0) c := by
      ext i; fin_cases i <;> simp [pt, heq]
    have hw0 : w x = 0 := by simp only [hw, heq, lt_irrefl, if_false]
    show Tendsto w (𝓝 x) (𝓝 (w x))
    rw [hw0, ← nhdsWithin_univ, ← Set.union_compl_self S, nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · have := hlim (x 0)
      rw [← hxpt] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp only [hw, if_pos hy.1]
    · refine tendsto_const_nhds.congr' ?_
      have hU : {y : R2 | y 1 < d} ∈ 𝓝 x := (isOpen_lt c1 continuous_const).mem_nhds hxd
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with y hy hyd
      have hyc : ¬ c < y 1 := fun h => hy ⟨h, hyd⟩
      simp only [hw, if_neg hyc]
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isOpen_lt c1 continuous_const).mem_nhds hgt] with y hy
    have hyc : ¬ c < y 1 := not_lt.2 (le_of_lt hy)
    simp only [hw, if_neg hyc]

lemma lap_cont (φ : R2 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (Laplacian.laplacian φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine continuous_finset_sum _ (fun i _ => ?_)
  have h2 : Continuous (iteratedFDeriv ℝ 2 φ) :=
    hφ.continuous_iteratedFDeriv (by first | exact WithTop.coe_le_coe.mpr le_top | simp | exact le_top)
  exact (continuous_eval_const _).comp h2

lemma lap_zero_off (φ : R2 → ℂ) (x : R2) (hx : x ∉ tsupport φ) :
    Laplacian.laplacian φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    have : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx
    filter_upwards [this] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
  simp

lemma fderiv_zero_off (φ : R2 → ℂ) (x : R2) (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 := by
  have hev : φ =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
    have : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx
    filter_upwards [this] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq]
  simp

end HWIF

theorem solution (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d)
    (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ {x | x 1 < d} →
      ∫ x, (if c < x 1 then v x else 0) * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0 := by
  intro φ hφ hφc hφd
  set S : Set R2 := {x | c < x 1 ∧ x 1 < d} with hS
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const HWIF.c1).inter (isOpen_lt HWIF.c1 continuous_const)
  set w : R2 → ℂ := fun x => if c < x 1 then v x else 0 with hw
  set g : R2 → ℂ := fun x => Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x with hg
  have hwc : ContinuousOn w {x | x 1 < d} :=
    HWIF.ext_cont c d v hv.continuousOn h0
  have hgc : Continuous g := (HWIF.lap_cont φ hφ).add (continuous_const.mul hφ.continuous)
  have hg0 : ∀ x, x ∉ tsupport φ → g x = 0 := by
    intro x hx
    simp only [hg, HWIF.lap_zero_off φ x hx, image_eq_zero_of_notMem_tsupport hx, mul_zero,
      add_zero]
  set F : R2 → ℂ := fun x => w x * g x with hF
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 (fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · have hxd : x 1 < d := hφd hx
      have : ContinuousAt w x :=
        hwc.continuousAt ((isOpen_lt HWIF.c1 continuous_const).mem_nhds hxd)
      exact this.mul hgc.continuousAt
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
      simp only [hF, hg0 y hy, mul_zero]
  have hFsupp : HasCompactSupport F := by
    refine hφc.mono' (fun x hx => ?_)
    by_contra hn
    exact hx (by simp only [hF, hg0 x hn, mul_zero])
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport hFsupp
  -- (a) the truncated integrals converge to `∫ F`
  have hA : Tendsto (fun e : ℝ => ∫ x, Set.indicator {x : R2 | e < x 1} F x)
      (𝓝[>] c) (𝓝 (∫ x, F x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖) ?_ ?_ hFi.norm ?_
    · exact Eventually.of_forall (fun e => (hFc.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_const HWIF.c1.measurable)))
    · exact Eventually.of_forall (fun e => Eventually.of_forall (fun x =>
        norm_indicator_le_norm_self _ _))
    · refine Eventually.of_forall (fun x => ?_)
      by_cases hx : c < x 1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hx] with e he
        rw [Set.indicator_of_mem (show x ∈ {x : R2 | e < x 1} from he.2)]
      · have hF0 : F x = 0 := by simp only [hF, hw, if_neg hx, zero_mul]
        rw [hF0]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with e he
        have : ¬ e < x 1 := fun h => hx (lt_trans he h)
        rw [Set.indicator_of_notMem (show x ∉ {x : R2 | e < x 1} from this)]
  -- rewrite the truncated integrals with the slab Green identity
  set B : ℝ → ℝ → ℂ := fun e t => φ (pt t e) * fderiv ℝ v (pt t e) (pt 0 1) -
    v (pt t e) * fderiv ℝ φ (pt t e) (pt 0 1) with hB
  have hEq : ∀ᶠ e in 𝓝[>] c, ∫ x, Set.indicator {x : R2 | e < x 1} F x = ∫ t, B e t := by
    filter_upwards [Ioo_mem_nhdsGT hcd] with e he
    rw [integral_indicator (measurableSet_lt measurable_const HWIF.c1.measurable)]
    rw [← slab_green_identity k c d v hv hH φ hφ hφc hφd e he.1 he.2]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const HWIF.c1.measurable)
      (fun x hx => ?_)
    have hx' : c < x 1 := lt_trans he.1 hx
    simp only [hF, hw, hg, if_pos hx']
  -- (b) the boundary integrals tend to zero
  have hB0 : Tendsto (fun e => ∫ t, B e t) (𝓝[>] c) (𝓝 0) := by
    have hpc : ∀ e : ℝ, Continuous fun t : ℝ => (pt t e : R2) := fun e => by
      unfold pt; fun_prop
    have hpc2 : ∀ t : ℝ, Continuous fun e : ℝ => (pt t e : R2) := fun t => by
      unfold pt; fun_prop
    have hdv : ContinuousOn (fun x => fderiv ℝ v x (pt 0 1)) S :=
      (hv.continuousOn_fderiv_of_isOpen hSo (by norm_num)).clm_apply continuousOn_const
    have hφd1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by
      first | exact WithTop.coe_le_coe.mpr le_top | simp | exact le_top)
    -- bounds
    obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
    have hout : ∀ t e : ℝ, R < |t| → (pt t e : R2) ∉ tsupport φ := by
      intro t e ht hmem
      have h1 := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 : |(pt t e : R2) 0| ≤ ‖(pt t e : R2)‖ := by
        have := PiLp.norm_apply_le (pt t e : R2) 0
        simpa [Real.norm_eq_abs] using this
      have h3 : (pt t e : R2) 0 = t := by simp [pt]
      rw [h3] at h2
      linarith
    set δ : ℝ := (d - c) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    set K : Set R2 := {x | |x 0| ≤ R ∧ c ≤ x 1 ∧ x 1 ≤ c + δ} with hK
    have hKc : IsCompact K := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · have c0 : Continuous fun x : R2 => x 0 := by fun_prop
        exact (isClosed_le (continuous_abs.comp c0) continuous_const).inter
          ((isClosed_le continuous_const HWIF.c1).inter (isClosed_le HWIF.c1 continuous_const))
      · refine (Metric.isBounded_closedBall (x := (0 : R2)) (r := R + |c| + |δ| + |c + δ|)).subset ?_
        intro x hx
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        obtain ⟨hx0, hx1, hx2⟩ := hx
        have hR0 : 0 ≤ R := by
          have := abs_nonneg (x 0); linarith
        have hb1 : |x 1| ≤ |c| + |c + δ| := by
          rw [abs_le]; constructor
          · have := neg_abs_le c; linarith [abs_nonneg (c + δ)]
          · have := le_abs_self (c + δ); linarith [abs_nonneg c]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        simp only [Real.norm_eq_abs, sq_abs]
        have h0' : (x 0) ^ 2 ≤ R ^ 2 := by
          have := sq_le_sq' (by linarith [abs_le.1 hx0]) (abs_le.1 hx0).2; simpa using this
        have h1' : (x 1) ^ 2 ≤ (|c| + |c + δ|) ^ 2 := by
          have := sq_le_sq' (by linarith [abs_le.1 hb1]) (abs_le.1 hb1).2; simpa using this
        nlinarith [abs_nonneg c, abs_nonneg δ, abs_nonneg (c + δ)]
    have hKd : K ⊆ {x | x 1 < d} := fun x hx => by
      show x 1 < d
      have := hx.2.2; rw [hδ] at this; linarith
    obtain ⟨M1, hM1⟩ := hKc.exists_bound_of_continuousOn (hwc.mono hKd)
    have hw2c : ContinuousOn (fun x : R2 => if c < x 1 then fderiv ℝ v x (pt 0 1) else 0)
        {x | x 1 < d} := HWIF.ext_cont c d _ hdv h1
    obtain ⟨M2, hM2⟩ := hKc.exists_bound_of_continuousOn (hw2c.mono hKd)
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    obtain ⟨Mφ', hMφ'⟩ := hφd1.bounded_above_of_compact_support (hφc.fderiv (𝕜 := ℝ))
    set Cst : ℝ := Mφ * M2 + M1 * (Mφ' * ‖(pt 0 1 : R2)‖) with hCst
    suffices hsuf : Tendsto (fun e => ∫ t, B e t) (𝓝[>] c) (𝓝 (∫ _t : ℝ, (0 : ℂ))) by
      simpa using hsuf
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => Set.indicator (Set.Icc (-R) R) (fun _ => Cst) t) ?_ ?_ ?_ ?_
    · -- measurability
      filter_upwards [Ioo_mem_nhdsGT hcd] with e he
      have hmaps : ∀ t : ℝ, (pt t e : R2) ∈ S := fun t => by
        show c < (pt t e : R2) 1 ∧ (pt t e : R2) 1 < d
        simp only [pt]; simpa using he
      have hvt : Continuous fun t : ℝ => v (pt t e) :=
        hv.continuousOn.comp_continuous (hpc e) hmaps
      have hdvt : Continuous fun t : ℝ => fderiv ℝ v (pt t e) (pt 0 1) :=
        hdv.comp_continuous (hpc e) hmaps
      have hφt : Continuous fun t : ℝ => φ (pt t e) := hφ.continuous.comp (hpc e)
      have hdφt : Continuous fun t : ℝ => fderiv ℝ φ (pt t e) (pt 0 1) :=
        (hφd1.comp (hpc e)).clm_apply continuous_const
      exact ((hφt.mul hdvt).sub (hvt.mul hdφt)).aestronglyMeasurable
    · -- domination
      filter_upwards [Ioo_mem_nhdsGT (show c < c + δ by linarith)] with e he
      refine Eventually.of_forall (fun t => ?_)
      by_cases ht : |t| ≤ R
      · have hmem : t ∈ Set.Icc (-R) R := abs_le.1 ht
        rw [Set.indicator_of_mem hmem]
        have hK' : (pt t e : R2) ∈ K := by
          refine ⟨by simpa [pt] using ht, by simp [pt]; exact he.1.le, by simp [pt]; exact he.2.le⟩
        have hce : c < (pt t e : R2) 1 := by simp [pt]; exact he.1
        have b1 := hM1 _ hK'
        have b2 := hM2 _ hK'
        simp only [hw, if_pos hce] at b1
        simp only [if_pos hce] at b2
        have b3 := hMφ (pt t e)
        have b4 : ‖fderiv ℝ φ (pt t e) (pt 0 1)‖ ≤ Mφ' * ‖(pt 0 1 : R2)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hMφ' _) (norm_nonneg _))
        simp only [hB]
        calc ‖φ (pt t e) * fderiv ℝ v (pt t e) (pt 0 1) - v (pt t e) * fderiv ℝ φ (pt t e) (pt 0 1)‖
            ≤ ‖φ (pt t e)‖ * ‖fderiv ℝ v (pt t e) (pt 0 1)‖ +
              ‖v (pt t e)‖ * ‖fderiv ℝ φ (pt t e) (pt 0 1)‖ := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul, norm_mul]
          _ ≤ Mφ * M2 + M1 * (Mφ' * ‖(pt 0 1 : R2)‖) := by
              have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans b3
              have hM10 : 0 ≤ M1 := (norm_nonneg _).trans b1
              gcongr
      · have hnot : t ∉ Set.Icc (-R) R := fun h => ht (abs_le.2 h)
        rw [Set.indicator_of_notMem hnot]
        have hn := hout t e (lt_of_not_ge ht)
        simp only [hB, image_eq_zero_of_notMem_tsupport hn, HWIF.fderiv_zero_off φ _ hn,
          zero_mul, ContinuousLinearMap.zero_apply, mul_zero, sub_zero, norm_zero, le_refl]
    · exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
    · -- pointwise limit
      refine Eventually.of_forall (fun t => ?_)
      have hpath : Tendsto (fun e : ℝ => (pt t e : R2)) (𝓝[>] c) (𝓝[S] (pt t c)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((hpc2 t).tendsto c).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hcd] with e he
          show c < (pt t e : R2) 1 ∧ (pt t e : R2) 1 < d
          simp only [pt]; simpa using he
      have hcont : Tendsto (fun e : ℝ => (pt t e : R2)) (𝓝[>] c) (𝓝 (pt t c)) :=
        ((hpc2 t).tendsto c).mono_left nhdsWithin_le_nhds
      have l1 := (h0 t).comp hpath
      have l2 := (h1 t).comp hpath
      have l3 := (hφ.continuous.tendsto _).comp hcont
      have hφd2 : Continuous fun x : R2 => fderiv ℝ φ x (pt 0 1) :=
        hφd1.clm_apply continuous_const
      have l4 := (hφd2.tendsto _).comp hcont
      have := (l3.mul l2).sub (l1.mul l4)
      simpa [hB] using this
  have hlim := (hA.congr' hEq)
  have := tendsto_nhds_unique hlim hB0
  simpa [hF, hw, hg] using this
