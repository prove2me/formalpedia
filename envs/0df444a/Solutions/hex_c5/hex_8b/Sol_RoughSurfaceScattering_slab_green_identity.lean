-- Prove2me | solution 1 for RoughSurfaceScattering.slab_green_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:14:39.428557+00:00
-- url     : https://prove2.me/submissions/b0548ce0-3382-4f9d-9594-41436d9d7336

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set InnerProductSpace
open RoughSurfaceScattering

namespace SGIF

lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, pt10_eq, pt01_eq]

noncomputable def Fl (v w : R2 → ℂ) (y u : R2) : ℂ :=
  v y * fderiv ℝ w y u - w y * fderiv ℝ v y u

lemma hasFDerivAt_Fl (O : Set R2) (hO : IsOpen O) (v w : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O)
    (hw : ContDiffOn ℝ 2 w O) (y : R2) (hy : y ∈ O) (u : R2) :
    HasFDerivAt (fun y => Fl v w y u)
      (v y • (fderiv ℝ (fderiv ℝ w) y).flip u + (fderiv ℝ w y u) • fderiv ℝ v y -
        (w y • (fderiv ℝ (fderiv ℝ v) y).flip u + (fderiv ℝ v y u) • fderiv ℝ w y)) y := by
  have hn := hO.mem_nhds hy
  have dv : DifferentiableAt ℝ v y := (hv.differentiableOn (by norm_num) y hy).differentiableAt hn
  have dw : DifferentiableAt ℝ w y := (hw.differentiableOn (by norm_num) y hy).differentiableAt hn
  have ddv : DifferentiableAt ℝ (fderiv ℝ v) y :=
    ((hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy).differentiableAt hn
  have ddw : DifferentiableAt ℝ (fderiv ℝ w) y :=
    ((hw.fderiv_of_isOpen hO (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy).differentiableAt hn
  have hDw : HasFDerivAt (fun y => fderiv ℝ w y u) ((fderiv ℝ (fderiv ℝ w) y).flip u) y := by
    have := ddw.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
    simpa using this
  have hDv : HasFDerivAt (fun y => fderiv ℝ v y u) ((fderiv ℝ (fderiv ℝ v) y).flip u) y := by
    have := ddv.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
    simpa using this
  exact (dv.hasFDerivAt.mul hDw).sub (dw.hasFDerivAt.mul hDv)

lemma div_Fl (O : Set R2) (hO : IsOpen O) (k : ℝ) (v w : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O)
    (hw : ContDiffOn ℝ 2 w O) (hvH : IsHelmholtzOn O k v)
    (y : R2) (hy : y ∈ O) :
    fderiv ℝ (fun y => Fl v w y (pt 1 0)) y (pt 1 0) +
      fderiv ℝ (fun y => Fl v w y (pt 0 1)) y (pt 0 1) =
      v y * (Laplacian.laplacian w y + ((k : ℂ) ^ 2) * w y) := by
  rw [(hasFDerivAt_Fl O hO v w hv hw y hy _).fderiv, (hasFDerivAt_Fl O hO v w hv hw y hy _).fderiv]
  have h1 := hvH y hy
  rw [lap_eq] at h1
  rw [lap_eq]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  linear_combination -(w y) * h1

lemma Fl_contDiffOn (O : Set R2) (hO : IsOpen O) (v w : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O)
    (hw : ContDiffOn ℝ 2 w O) (u : R2) : ContDiffOn ℝ 1 (fun y => Fl v w y u) O := by
  have h1 := (hw.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply (contDiffOn_const (c := u))
  have h2 := (hv.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply (contDiffOn_const (c := u))
  exact ((hv.of_le (by norm_num)).mul h1).sub ((hw.of_le (by norm_num)).mul h2)

lemma fderiv_eq_zero_of_eventually_zero {f : R2 → ℂ} {y : R2}
    (hf : ∀ᶠ z in 𝓝 y, f z = 0) : fderiv ℝ f y = 0 := by
  have hf' : f =ᶠ[𝓝 y] fun _ => (0 : ℂ) := hf
  rw [hf'.fderiv_eq]; simp

lemma abs_coord_le (y : R2) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- Off the topological support of `w`, the flux `Fl v w · u` vanishes near the point. -/
lemma Fl_ev_zero (v w : R2 → ℂ) (y : R2) (hy : y ∉ tsupport w) (u : R2) :
    ∀ᶠ z in 𝓝 y, Fl v w z u = 0 := by
  filter_upwards [(isClosed_tsupport w).isOpen_compl.mem_nhds hy] with z hz
  have h0 : w z = 0 := image_eq_zero_of_notMem_tsupport hz
  have h1 : fderiv ℝ w z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ (Function.mem_support.mpr h))
  simp [Fl, h0, h1]

lemma hasDerivAt_pt1 (t s : ℝ) : HasDerivAt (fun t => pt t s) (pt 1 0) t := by
  have e : (fun t => pt t s) = fun t => t • pt 1 0 + pt 0 s := by
    funext t; ext i; fin_cases i <;> simp [pt]
  rw [e]
  simpa using ((hasDerivAt_id t).smul_const (pt 1 0)).add_const (pt 0 s)

lemma hasDerivAt_pt2 (t s : ℝ) : HasDerivAt (fun s => pt t s) (pt 0 1) s := by
  have e : (fun s => pt t s) = fun s => s • pt 0 1 + pt t 0 := by
    funext s; ext i; fin_cases i <;> simp [pt]
  rw [e]
  simpa using ((hasDerivAt_id s).smul_const (pt 0 1)).add_const (pt t 0)

lemma notIcc {R t : ℝ} (h : t ∉ Icc (-R) R) : R < |t| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [lt_abs]; right; linarith
  · rw [lt_abs]; left; exact h

end SGIF

open SGIF in
theorem solution (k : ℝ) (c d : ℝ) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (φ : R2 → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφd : tsupport φ ⊆ {x | x 1 < d}) (e : ℝ) (hce : c < e) (hed : e < d) :
    ∫ x in {x : R2 | e < x 1}, v x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) =
      ∫ t : ℝ, (φ (pt t e) * fderiv ℝ v (pt t e) (pt 0 1) -
        v (pt t e) * fderiv ℝ φ (pt t e) (pt 0 1)) := by
  set S : Set R2 := {x | c < x 1 ∧ x 1 < d} with hS
  have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
  have hSo : IsOpen S := (isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)
  have hφ2 : ContDiffOn ℝ 2 φ S :=
    (hφ.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | simp | exact le_top)).contDiffOn
  have hcase : ∀ x : R2, c < x 1 → x ∈ S ∨ x ∉ tsupport φ := by
    intro x hx
    by_cases h : x 1 < d
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr fun hm => h (hφd hm)
  have dF : ∀ u x, c < x 1 →
      HasFDerivAt (fun y => Fl v φ y u) (fderiv ℝ (fun y => Fl v φ y u) x) x := by
    intro u x hx
    rcases hcase x hx with h | h
    · exact (hasFDerivAt_Fl S hSo v φ hv hφ2 x h u).differentiableAt.hasFDerivAt
    · exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
        (Fl_ev_zero v φ x h u)).hasFDerivAt
  have dzero : ∀ u w x, x ∉ tsupport φ → fderiv ℝ (fun y => Fl v φ y u) x w = 0 := by
    intro u w x hx
    rw [fderiv_eq_zero_of_eventually_zero (Fl_ev_zero v φ x hx u)]; rfl
  have Fzero : ∀ u x, x ∉ tsupport φ → Fl v φ x u = 0 := fun u x hx =>
    (Fl_ev_zero v φ x hx u).self_of_nhds
  have dcont : ∀ u w x, c < x 1 →
      ContinuousAt (fun y => fderiv ℝ (fun y => Fl v φ y u) y w) x := by
    intro u w x hx
    rcases hcase x hx with h | h
    · have := (Fl_contDiffOn S hSo v φ hv hφ2 u).continuousOn_fderiv_of_isOpen hSo le_rfl
      exact (this.continuousAt (hSo.mem_nhds h)).clm_apply continuousAt_const
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with z hz
      exact (dzero u w z hz).symm
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  have out1 : ∀ t s, R < |t| → pt t s ∉ tsupport φ := by
    intro t s ht hm
    have h1 := hR hm
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := abs_coord_le (pt t s) 0
    rw [show (pt t s) 0 = t by simp [pt]] at h2
    linarith
  have out2 : ∀ t s, R < |s| → pt t s ∉ tsupport φ := by
    intro t s ht hm
    have h1 := hR hm
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := abs_coord_le (pt t s) 1
    rw [show (pt t s) 1 = s by simp [pt]] at h2
    linarith
  set D1 : R2 → ℂ := fun x => fderiv ℝ (fun y => Fl v φ y (pt 1 0)) x (pt 1 0) with hD1
  set D2 : R2 → ℂ := fun x => fderiv ℝ (fun y => Fl v φ y (pt 0 1)) x (pt 0 1) with hD2
  set A : Set R2 := {x : R2 | e < x 1} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hc1.measurable
  -- step 1: rewrite the integrand as a divergence
  have step1 : ∫ x in A, v x * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) =
      ∫ x in A, (D1 x + D2 x) := by
    refine setIntegral_congr_fun hAm fun x hx => ?_
    have hx' : c < x 1 := lt_trans hce hx
    rcases hcase x hx' with h | h
    · exact (div_Fl S hSo k v φ hv hφ2 hH x h).symm
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport h
      have hdd : fderiv ℝ (fderiv ℝ φ) x = 0 := by
        have hev : fderiv ℝ φ =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with z hz
          by_contra hne
          exact hz (support_fderiv_subset ℝ (Function.mem_support.mpr hne))
        rw [hev.fderiv_eq]; simp
      simp only [hD1, hD2, dzero _ _ x h, lap_eq, hdd, h0]
      simp
  -- integrability
  have intg : ∀ f : R2 → ℂ, (∀ x, c < x 1 → ContinuousAt f x) →
      (∀ x, x ∉ tsupport φ → f x = 0) → IntegrableOn f A := by
    intro f hf hz
    have hK : IsCompact (tsupport φ ∩ {x : R2 | e ≤ x 1}) :=
      hφc.isCompact.inter_right (isClosed_le continuous_const hc1)
    have hi : IntegrableOn f (tsupport φ ∩ {x : R2 | e ≤ x 1}) :=
      ContinuousOn.integrableOn_compact hK fun x hx =>
        (hf x (lt_of_lt_of_le hce hx.2)).continuousWithinAt
    exact hi.of_forall_diff_eq_zero hAm fun x hx =>
      hz x fun hm => hx.2 ⟨hm, (show e ≤ x 1 from le_of_lt hx.1)⟩
  have i1 : IntegrableOn D1 A := intg D1 (fun x hx => dcont _ _ x hx) (fun x hx => dzero _ _ x hx)
  have i2 : IntegrableOn D2 A := intg D2 (fun x hx => dcont _ _ x hx) (fun x hx => dzero _ _ x hx)
  rw [step1, integral_add i1 i2]
  -- transport to ℝ × ℝ
  set E : R2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hE : MeasurePreserving E volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hEs : ∀ z : ℝ × ℝ, E.symm z = pt z.1 z.2 := by
    intro z; ext i; fin_cases i <;> rfl
  have tr : ∀ D : R2 → ℂ, IntegrableOn D A →
      (∫ x in A, D x) = ∫ z : ℝ × ℝ, (if e < z.2 then D (pt z.1 z.2) else 0) ∧
      Integrable (fun z : ℝ × ℝ => if e < z.2 then D (pt z.1 z.2) else 0) := by
    intro D hD
    have hpt : ∀ z : ℝ × ℝ, A.indicator D (E.symm z) = if e < z.2 then D (pt z.1 z.2) else 0 := by
      intro z
      rw [hEs, Set.indicator_apply]
      simp [hA, pt]
    constructor
    · rw [← integral_indicator hAm, ← hE.symm.integral_comp' (A.indicator D)]
      exact integral_congr_ae (Eventually.of_forall hpt)
    · have := (hE.symm.integrable_comp_emb E.symm.measurableEmbedding).mpr
        ((integrable_indicator_iff hAm).mpr hD)
      exact this.congr (Eventually.of_forall hpt)
  obtain ⟨t1, j1⟩ := tr D1 i1
  obtain ⟨t2, j2⟩ := tr D2 i2
  have j1' : Integrable (fun z : ℝ × ℝ => if e < z.2 then D1 (pt z.1 z.2) else 0)
      ((volume : Measure ℝ).prod volume) := by rw [← Measure.volume_eq_prod]; exact j1
  have j2' : Integrable (fun z : ℝ × ℝ => if e < z.2 then D2 (pt z.1 z.2) else 0)
      ((volume : Measure ℝ).prod volume) := by rw [← Measure.volume_eq_prod]; exact j2
  rw [t1, t2, Measure.volume_eq_prod, integral_prod_symm _ j1', integral_prod _ j2']
  -- horizontal part vanishes
  have h1 : ∀ s : ℝ, ∫ t : ℝ, (if e < (t, s).2 then D1 (pt (t, s).1 (t, s).2) else 0) = 0 := by
    intro s
    by_cases hs : e < s
    · simp only [hs, if_true]
      have hs' : ∀ t : ℝ, c < (pt t s) 1 := fun t => by simp [pt]; linarith
      have cpt : Continuous fun t : ℝ => pt t s := continuous_iff_continuousAt.mpr
        fun t => (hasDerivAt_pt1 t s).continuousAt
      refine integral_eq_zero_of_hasDerivAt_of_integrable
        (f := fun t => Fl v φ (pt t s) (pt 1 0)) (fun t => ?_) ?_ ?_
      · exact (dF _ _ (hs' t)).comp_hasDerivAt t (hasDerivAt_pt1 t s)
      · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact continuous_iff_continuousAt.mpr fun t =>
            (dcont _ _ _ (hs' t)).comp (f := fun t => pt t s) cpt.continuousAt
        · exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
            fun t ht => dzero _ _ _ (out1 t s (notIcc ht))
      · refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact continuous_iff_continuousAt.mpr fun t =>
            (dF _ _ (hs' t)).differentiableAt.continuousAt.comp (f := fun t => pt t s)
              cpt.continuousAt
        · exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
            fun t ht => Fzero _ _ (out1 t s (notIcc ht))
    · simp [hs]
  -- vertical part: fundamental theorem of calculus on the ray
  have h2 : ∀ t : ℝ, ∫ s : ℝ, (if e < (t, s).2 then D2 (pt (t, s).1 (t, s).2) else 0) =
      φ (pt t e) * fderiv ℝ v (pt t e) (pt 0 1) - v (pt t e) * fderiv ℝ φ (pt t e) (pt 0 1) := by
    intro t
    have hs' : ∀ s : ℝ, e ≤ s → c < (pt t s) 1 := fun s hs => by simp [pt]; linarith
    have cpt : Continuous fun s : ℝ => pt t s := continuous_iff_continuousAt.mpr
      fun s => (hasDerivAt_pt2 t s).continuousAt
    have hI : (fun s : ℝ => if e < (t, s).2 then D2 (pt (t, s).1 (t, s).2) else 0) =
        (Ioi e).indicator fun s => D2 (pt t s) := by
      funext s; simp [Set.indicator_apply]
    rw [hI, integral_indicator measurableSet_Ioi]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (f := fun s => Fl v φ (pt t s) (pt 0 1)) (m := 0)]
    · simp only [Fl]; ring
    · exact ((dF _ _ (hs' e le_rfl)).differentiableAt.continuousAt.comp (f := fun s => pt t s)
        cpt.continuousAt).continuousWithinAt
    · intro s hs
      exact (dF _ _ (hs' s (le_of_lt hs))).comp_hasDerivAt s (hasDerivAt_pt2 t s)
    · have hK : IntegrableOn (fun s => D2 (pt t s)) (Icc e (max e R)) :=
        ContinuousOn.integrableOn_compact isCompact_Icc fun s hs =>
          ((dcont _ _ _ (hs' s hs.1)).comp (f := fun s => pt t s) cpt.continuousAt).continuousWithinAt
      refine hK.of_forall_diff_eq_zero measurableSet_Ioi fun s hs => ?_
      have : max e R < s := by
        by_contra hh; exact hs.2 ⟨le_of_lt hs.1, le_of_not_gt hh⟩
      exact dzero _ _ _ (out2 t s (lt_of_lt_of_le (lt_of_le_of_lt (le_max_right e R) this)
        (le_abs_self s)))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max R 0)] with s hs
      exact (Fzero _ _ (out2 t s (lt_of_le_of_lt (le_max_left R 0)
        (lt_of_lt_of_le hs (le_abs_self s))))).symm
  simp only [h1, integral_zero, zero_add]
  exact integral_congr_ae (Eventually.of_forall h2)
