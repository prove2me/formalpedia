-- Prove2me | solution 1 for FiniteEnergyPlane.exists_graph_param_of_close_graphChart
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T15:32:46.842098+00:00
-- url     : https://prove2.me/submissions/99a05eb1-9904-4c64-b88b-b747ac23a09b

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib
import Theorems.hex_69.hex_b4.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_of_comp_eq
import Theorems.hex_e6.hex_f3.Thm_FiniteEnergyPlane_exists_contDiffOn_compl_eqOn_closedBall_diff
import Theorems.hex_79.hex_85.Thm_FiniteEnergyPlane_exists_contDiff_hasCompactSupport_leftInverse_of_injOn
import Theorems.hex_b4.hex_3b.Thm_FiniteEnergyPlane_exists_section_of_close_param
import Theorems.hex_b0.hex_ac.Thm_FiniteEnergyPlane_exists_real_fibre_preimage_of_lift
import Theorems.hex_de.hex_7f.Thm_FiniteEnergyPlane_exists_fibre_coordinates_of_close_graphChart



namespace FiniteEnergyPlane

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff Real

/-- Mean value inequality on the closed unit disk with finitely many exceptional points. -/
theorem sec_lip_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Γ : Finset ℂ) (d : ℂ → E) (κ : ℝ) (hc : ContinuousOn d (closedBall 0 1))
    (hs : ContDiffOn ℝ 1 d (ball 0 1 \ (Γ : Set ℂ)))
    (hd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ‖fderiv ℝ d z‖ ≤ κ) :
    ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, ‖d y - d x‖ ≤ κ * ‖y - x‖ := by
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) := isOpen_ball.sdiff Γ.finite_toSet.isClosed
  have hball : ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, ‖d y - d x‖ ≤ κ * ‖y - x‖ := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    set γ : ℝ → ℂ := fun t => x + t • (y - x) with hγ
    have hγc : Continuous γ := by fun_prop
    have hγinj : Function.Injective γ := fun s t hst => by
      simp only [hγ, add_right_inj] at hst
      exact smul_left_injective ℝ (sub_ne_zero.2 hxy.symm) hst
    have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht =>
      (convex_ball (0 : ℂ) 1).add_smul_sub_mem hx hy ht
    set S : Set ℝ := γ ⁻¹' (Γ : Set ℂ) with hS
    have hSf : S.Finite := Γ.finite_toSet.preimage hγinj.injOn
    set f' : ℝ → E := fun t => fderiv ℝ d (γ t) (y - x) with hf'
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ S → HasDerivAt (fun t => d (γ t)) (f' t) t := by
      intro t ht htS
      have h1 : HasDerivAt γ (y - x) t := by
        have h := ((hasDerivAt_id t).smul_const (y - x)).const_add x
        rw [one_smul] at h
        exact h
      have h2 : DifferentiableAt ℝ d (γ t) :=
        (hs.contDiffAt (hO.mem_nhds ⟨hγm t ht, htS⟩)).differentiableAt one_ne_zero
      exact h2.hasFDerivAt.comp_hasDerivAt t h1
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ S → ‖f' t‖ ≤ κ * ‖y - x‖ := fun t ht htS =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hd _ ⟨hγm t ht, htS⟩) (norm_nonneg _))
    have hfc : ContinuousOn f' (Icc 0 1 \ S) := by
      have h1 : ContinuousOn (fderiv ℝ d) (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
        hs.continuousOn_fderiv_of_isOpen hO le_rfl
      exact (h1.comp hγc.continuousOn fun t ht => ⟨hγm t ht.1, ht.2⟩).clm_apply continuousOn_const
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ S := hSf.countable.ae_notMem _
    have hint : IntervalIntegrable f' volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      have hmeas : MeasurableSet (Icc (0 : ℝ) 1 \ S) := measurableSet_Icc.diff hSf.measurableSet
      have hset : (Icc (0 : ℝ) 1 \ S : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) 1 :=
        diff_null_ae_eq_self (hSf.measure_zero _)
      refine IntegrableOn.congr_set_ae ?_ hset.symm
      haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1 \ S)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono diff_subset).trans_lt measure_Icc_lt_top⟩
      exact Integrable.of_bound (hfc.aestronglyMeasurable hmeas) (κ * ‖y - x‖)
        ((ae_restrict_mem hmeas).mono fun t ht => hbd t ht.1 ht.2)
    have hF := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => d (γ t)) f' zero_le_one
      hSf.countable ((hc.mono ball_subset_closedBall).comp hγc.continuousOn hγm)
      (fun t ht => hder t (Ioo_subset_Icc_self ht.1) ht.2) hint
    have h0 : γ 0 = x := by simp [hγ]
    have h1 : γ 1 = y := by simp [hγ]
    simp only [h0, h1] at hF
    rw [← hF]
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := 1) (f := f')
      (C := κ * ‖y - x‖) (by
        filter_upwards [hae] with t ht ht'
        rw [uIoc_of_le zero_le_one] at ht'
        exact hbd t (Ioc_subset_Icc_self ht') ht)
    simpa using this
  intro x hx y hy
  have hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun s : ℝ => s • z) (𝓝[<] 1)
      (𝓝[closedBall 0 1] z) := fun z hz => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact mul_le_one₀ hs.2.le (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
  have hb : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ s : ℝ in 𝓝[<] 1, s • z ∈ ball (0 : ℂ) 1 := fun z hz => by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith [hs.1, hs.2, norm_nonneg z]
  have hx' := (hc x hx).tendsto.comp (hlim x hx)
  have hy' := (hc y hy).tendsto.comp (hlim y hy)
  refine le_of_tendsto_of_tendsto (hy'.sub hx').norm
    ((((tendsto_nhds_of_tendsto_nhdsWithin (hlim y hy)).sub
      (tendsto_nhds_of_tendsto_nhdsWithin (hlim x hx))).norm).const_mul κ) ?_
  filter_upwards [hb x hx, hb y hy] with s h1 h2 using hball _ h1 _ h2

/-- A map of the closed unit disk, Lipschitz-close to the identity and preserving the unit circle,
is a bijection of the open disk. -/
theorem sec_disk_bijOn (P : ℂ → ℂ)
    (hL : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      ‖(P y - y) - (P x - x)‖ ≤ 1 / 2 * ‖y - x‖)
    (h1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P z - z‖ ≤ 1 / 2)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, P z ∈ sphere (0 : ℂ) 1) :
    BijOn P (ball 0 1) (ball 0 1) ∧ InjOn P (closedBall 0 1) ∧
      SurjOn P (sphere 0 1) (sphere 0 1) := by
  have hlow : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ := fun x hx y hy => by
    have h := hL x hx y hy
    have h2 : y - x = (P y - P x) - ((P y - y) - (P x - x)) := by ring
    have h3 := norm_sub_le (P y - P x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith
  have hup : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      ‖P y - P x‖ ≤ 2 * ‖y - x‖ := fun x hx y hy => by
    have h := hL x hx y hy
    have h2 : P y - P x = (y - x) + ((P y - y) - (P x - x)) := by ring
    have h3 := norm_add_le (y - x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith [norm_nonneg (y - x)]
  have hinj : InjOn P (closedBall 0 1) := fun x hx y hy hxy => by
    have := hlow x hx y hy
    rw [hxy, sub_self, norm_zero] at this
    have h0 : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  have hc : ContinuousOn P (closedBall 0 1) := by
    refine LipschitzOnWith.continuousOn (K := 2) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    exact hup y hy x hx
  -- the circle
  have hcirc : SurjOn P (sphere 0 1) (sphere 0 1) := by
    intro y hy
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    set E : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I) with hE
    have hE1 : ∀ θ, ‖E θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
    have hEs : ∀ θ, E θ ∈ sphere (0 : ℂ) 1 := fun θ => mem_sphere_zero_iff_norm.2 (hE1 θ)
    have hEc : Continuous E := by fun_prop
    set q : ℝ → ℂ := fun θ => P (E θ) * Complex.exp (-(θ * Complex.I)) with hq
    have hqE : ∀ θ, q θ * E θ = P (E θ) := fun θ => by
      simp only [hq, hE, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hq1 : ∀ θ, ‖q θ‖ = 1 := fun θ => by
      have := congrArg norm (hqE θ)
      rw [norm_mul, hE1, mul_one, mem_sphere_zero_iff_norm.1 (hS _ (hEs θ))] at this
      exact this
    have hqn : ∀ θ, ‖q θ - 1‖ ≤ 1 / 2 := fun θ => by
      have h := h1 _ (sphere_subset_closedBall (hEs θ))
      have h2 : P (E θ) - E θ = (q θ - 1) * E θ := by rw [sub_mul, hqE, one_mul]
      rwa [h2, norm_mul, hE1, mul_one] at h
    have hqc : Continuous q := by
      refine (hc.comp_continuous hEc fun θ => sphere_subset_closedBall (hEs θ)).mul ?_
      fun_prop
    have hqs : ∀ θ, q θ ∈ Complex.slitPlane := fun θ => by
      left
      have h2 := (Complex.abs_re_le_norm (q θ - 1)).trans (hqn θ)
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith [(abs_le.1 h2).1]
    set φ : ℝ → ℝ := fun θ => θ + (q θ).arg with hφ
    have hφc : Continuous φ := continuous_id.add
      (continuous_iff_continuousAt.2 fun θ =>
        (Complex.continuousAt_arg (hqs θ)).comp hqc.continuousAt)
    have hmem : y.arg ∈ Icc (φ (y.arg - π)) (φ (y.arg + π)) := by
      constructor
      · have := Complex.arg_le_pi (q (y.arg - π)); simp only [hφ]; linarith
      · have := Complex.neg_pi_lt_arg (q (y.arg + π)); simp only [hφ]; linarith
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (by linarith [Real.pi_pos]) hφc.continuousOn hmem
    refine ⟨E θ, hEs θ, ?_⟩
    rw [← hqE θ]
    have h3 : q θ = Complex.exp ((q θ).arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (q θ)
      rw [hq1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have h4 : y = Complex.exp (y.arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I y
      rw [hy1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [h3, h4, ← hθ]
    simp only [hE, hφ, ← Complex.exp_add]
    push_cast
    congr 1; ring
  have hbB : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hnot : ∀ x ∈ ball (0 : ℂ) 1, P x ∉ sphere (0 : ℂ) 1 := fun x hx h => by
    obtain ⟨x', hx', hxx⟩ := hcirc h
    have := hinj (sphere_subset_closedBall hx') (hbB hx) hxx
    rw [this] at hx'
    exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 hx')
  have hpre : IsPreconnected (P '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hc.mono hbB)
  have hmaps : MapsTo P (ball 0 1) (ball 0 1) := by
    have h := hpre.subset_or_subset (u := ball 0 1) (v := (closedBall 0 1)ᶜ) isOpen_ball
      isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left hbB) (by
        rintro _ ⟨x, hx, rfl⟩
        have hne : ‖P x‖ ≠ 1 := fun h => hnot x hx (mem_sphere_zero_iff_norm.2 h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl (mem_ball_zero_iff.2 h)
        · exact Or.inr fun hc => absurd (mem_closedBall_zero_iff.1 hc) (not_le.2 h))
    rcases h with h | h
    · exact fun x hx => h (mem_image_of_mem _ hx)
    · exfalso
      refine h (mem_image_of_mem _ (mem_ball_self one_pos)) ?_
      have := h1 0 (mem_closedBall_self zero_le_one)
      rw [sub_zero] at this
      exact mem_closedBall_zero_iff.2 (this.trans (by norm_num))
  refine ⟨⟨hmaps, hinj.mono hbB, ?_⟩, hinj, hcirc⟩
  have happ : ApproximatesLinearOn P ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (ball 0 1) (1 / 2) := fun x hx y hy => by
    have h := hL y (hbB hy) x (hbB hx)
    have h2 : P x - P y - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
        (P x - x) - (P y - y) := by simp; ring
    rw [h2]
    simpa using h
  have hopen : IsOpen (P '' ball 0 1) := by
    refine happ.open_image (f' := ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ))
      (ContinuousLinearEquiv.refl ℝ ℂ).toNonlinearRightInverse isOpen_ball (Or.inr ?_)
    have h2 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ ≤ 1 := by
      exact_mod_cast ContinuousLinearMap.norm_id_le
    have h3 : (1 : NNReal) ≤ ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
      refine (one_le_inv₀ ?_).2 h2
      have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖ = 1 := by
        exact ContinuousLinearMap.norm_id
      exact_mod_cast this ▸ one_pos
    exact lt_of_lt_of_le (by norm_num) h3
  have hK : IsClosed (P '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed
  have h := (convex_ball (0 : ℂ) 1).isPreconnected.subset_or_subset (u := P '' ball 0 1)
    (v := (P '' closedBall 0 1)ᶜ) hopen hK.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono hbB)) (by
      intro y hy
      by_cases hyK : y ∈ P '' closedBall 0 1
      · obtain ⟨x, hx, rfl⟩ := hyK
        left
        rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
        · exact mem_image_of_mem _ (mem_ball_zero_iff.2 h)
        · exact absurd (mem_sphere_zero_iff_norm.1 (hS x (mem_sphere_zero_iff_norm.2 h)))
            (mem_ball_zero_iff.1 hy).ne
      · exact Or.inr hyK)
  rcases h with h | h
  · exact h
  · exact absurd (mem_image_of_mem P (hbB (mem_ball_self one_pos)))
      (h (hmaps (mem_ball_self one_pos)))

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem sec_iter_scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : E) {l : ℝ} (hl : 0 < l) (k : ℕ)
    (q : E) : ‖iteratedFDeriv ℝ k (fun q => f (a + l • q)) q‖ =
      l ^ k * ‖iteratedFDeriv ℝ k f (a + l • q)‖ := by
  let g : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne')
  have hg : ∀ x, g x = l • x := fun x => rfl
  have h1 : (fun q => f (a + l • q)) = (fun y => f (a + y)) ∘ g := by ext x; simp [hg]
  have h0 := g.iteratedFDerivWithin_comp_right (fun y => f (a + y)) uniqueDiffOn_univ
    (mem_univ (g q)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left, hg] at h0
  rw [h1, h0]
  have h2 : (iteratedFDeriv ℝ k f (a + l • q)).compContinuousLinearMap
      (fun _ => (g : E →L[ℝ] E)) = (l ^ k) • iteratedFDeriv ℝ k f (a + l • q) := by
    ext m
    have : (fun i => (g : E →L[ℝ] E) (m i)) = fun i => l • m i := rfl
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, this,
      ContinuousMultilinearMap.smul_apply]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem sec_cylWeight_pos {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z :=
  Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hw))

theorem sec_cylWeight_continuous (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight; fun_prop

theorem sec_exists_ccwLoop {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : ∃ t : ℝ, ccwLoop 1 t = ζ := by
  refine ⟨ζ.arg / (2 * π), ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I ζ
  rw [mem_sphere_zero_iff_norm.1 hζ, Complex.ofReal_one, one_mul] at h1
  have h2 : 2 * π * (ζ.arg / (2 * π)) = ζ.arg := by field_simp
  rw [ccwLoop, h2, Complex.ofReal_one, one_mul, h1]

theorem sec_ccwLoop_mem (t : ℝ) : ccwLoop 1 t ∈ sphere (0 : ℂ) 1 := by
  simp [ccwLoop, Complex.norm_exp]

/-- closure of the punctured open disk -/
theorem sec_mem_closure {Γ₀ : Finset ℂ} {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :
    x ∈ closure (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := by
  have h : x ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hx.1
  have hO : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have := hO.inter_closure (t := ball (0 : ℂ) 1) ⟨hx.2, h⟩
  rwa [inter_comm, ← diff_eq] at this

/-- a linear map within `1/2` of the identity -/
theorem sec_near_id {L : ℂ →L[ℝ] ℂ} (hL : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    (∀ v, ‖v‖ ≤ 2 * ‖L v‖) ∧ Function.Bijective L := by
  have h1 : ∀ v, ‖v‖ ≤ 2 * ‖L v‖ := fun v => by
    have h := (L - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le hL v
    have h2 : v = L v - (L - ContinuousLinearMap.id ℝ ℂ) v := by simp
    have h3 := norm_sub_le (L v) ((L - ContinuousLinearMap.id ℝ ℂ) v)
    rw [← h2] at h3
    linarith
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun a ha => by
    have := h1 a
    rw [ha, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  exact ⟨h1, hinj, LinearMap.injective_iff_surjective (f := (L : ℂ →ₗ[ℝ] ℂ)).1 hinj⟩

/-- The extended base map. -/
theorem sec_base (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (pr : ℂ → ℂ) (κ : ℝ)
    (hpr : ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ))) (hκ : κ ≤ 1 / 2)
    (hκw : ∀ z ∈ ball (0 : ℂ) 1, κ * cylWeight Γ₀ z ≤ 1 / 2)
    (hcl : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ * cylWeight Γ₀ z ∧
      ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ)
    (hS : ∀ t : ℝ, ‖pr (ccwLoop 1 t)‖ = 1) :
    ∃ P : ℂ → ℂ, (∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z) ∧ (∀ z ∈ (Γ₀ : Set ℂ), P z = z) ∧
      (∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ ∧ ‖P y - P x‖ ≤ 2 * ‖y - x‖) ∧
      BijOn P (ball 0 1) (ball 0 1) ∧ InjOn P (closedBall 0 1) ∧
      SurjOn P (sphere 0 1) (sphere 0 1) ∧ MapsTo P (sphere 0 1) (sphere 0 1) := by
  classical
  set P : ℂ → ℂ := fun z => if z ∈ (Γ₀ : Set ℂ) then z else pr z with hP
  have hP1 : ∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z := fun z hz => if_neg hz
  have hP2 : ∀ z ∈ (Γ₀ : Set ℂ), P z = z := fun z hz => if_pos hz
  have hcompl : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hPe : ∀ z, z ∉ (Γ₀ : Set ℂ) → P =ᶠ[𝓝 z] pr := fun z hz => by
    filter_upwards [hcompl.mem_nhds hz] with y hy using hP1 y hy
  have hκ0 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), 0 ≤ κ := fun z hz =>
    (norm_nonneg _).trans (hcl z hz).2
  have hdb : ∀ z ∈ ball (0 : ℂ) 1, ‖P z - z‖ ≤ |κ| * cylWeight Γ₀ z := fun z hz => by
    by_cases h : z ∈ (Γ₀ : Set ℂ)
    · rw [hP2 z h, sub_self, norm_zero]
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    · rw [hP1 z h]
      exact (hcl z ⟨hz, h⟩).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (sec_cylWeight_pos h).le)
  have hdc : ContinuousOn (fun z => P z - z) (closedBall 0 1) := by
    intro z hz
    by_cases h : z ∈ (Γ₀ : Set ℂ)
    · refine ContinuousAt.continuousWithinAt ?_
      have hw : cylWeight Γ₀ z = 0 := Finset.prod_eq_zero (Finset.mem_coe.1 h) (by simp)
      have h0 : Tendsto (fun x => |κ| * cylWeight Γ₀ x) (𝓝 z) (𝓝 0) := by
        have := (continuous_const.mul (sec_cylWeight_continuous Γ₀)).tendsto
          (f := fun x => |κ| * cylWeight Γ₀ x) z
        simpa [hw] using this
      have h1 : Tendsto (fun x => P x - x) (𝓝 z) (𝓝 0) :=
        squeeze_zero_norm' (by
          filter_upwards [isOpen_ball.mem_nhds (hΓ₀ h)] with x hx using hdb x hx) h0
      show Tendsto (fun x => P x - x) (𝓝 z) (𝓝 (P z - z))
      rw [hP2 z h, sub_self]; exact h1
    · have h1 : ContinuousWithinAt pr (closedBall 0 1) z := by
        have := (hpr.continuousOn z ⟨hz, h⟩)
        refine this.mono_of_mem_nhdsWithin ?_
        rw [diff_eq]
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hcompl.mem_nhds h))
      exact (h1.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds (hPe z h)) (hP1 z h)).sub
        continuousWithinAt_id
  have hds : ContDiffOn ℝ 1 (fun z => P z - z) (ball 0 1 \ (Γ₀ : Set ℂ)) := by
    have h1 : ContDiffOn ℝ 1 (fun z => pr z - z) (ball 0 1 \ (Γ₀ : Set ℂ)) :=
      ((hpr.mono (diff_subset_diff_left ball_subset_closedBall)).of_le
        (by exact_mod_cast le_top)).sub contDiffOn_id
    exact h1.congr fun z hz => by rw [hP1 z hz.2]
  have hdd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖fderiv ℝ (fun z => P z - z) z‖ ≤ 1 / 2 := by
    intro z hz
    have hd : DifferentiableAt ℝ pr z := ((hpr.mono (diff_subset_diff_left
      ball_subset_closedBall)).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have h1 : (fun z => P z - z) =ᶠ[𝓝 z] fun z => pr z - z := by
      filter_upwards [hPe z hz.2] with y hy; rw [hy]
    rw [h1.fderiv_eq, fderiv_fun_sub hd differentiableAt_fun_id, fderiv_fun_id]
    exact (hcl z hz).2.trans hκ
  have hL := sec_lip_finite Γ₀ (fun z => P z - z) (1 / 2) hdc hds hdd
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P z - z‖ ≤ 1 / 2 := by
    intro z hz
    refine ContinuousWithinAt.closure_le (s := ball (0 : ℂ) 1)
      (by rw [closure_ball _ one_ne_zero]; exact hz)
      ((hdc z hz).mono ball_subset_closedBall).norm continuousWithinAt_const fun y hy => ?_
    by_cases h : y ∈ (Γ₀ : Set ℂ)
    · rw [hP2 y h, sub_self, norm_zero]; norm_num
    · rw [hP1 y h]; exact (hcl y ⟨hy, h⟩).1.trans (hκw y hy)
  have hsG : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) := fun z hz h =>
    (mem_ball_zero_iff.1 (hΓ₀ h)).ne (mem_sphere_zero_iff_norm.1 hz)
  have hS' : ∀ z ∈ sphere (0 : ℂ) 1, P z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    obtain ⟨t, rfl⟩ := sec_exists_ccwLoop hz
    rw [hP1 _ (hsG _ hz)]
    exact mem_sphere_zero_iff_norm.2 (hS t)
  obtain ⟨h2, h3, h4⟩ := sec_disk_bijOn P hL h1 hS'
  refine ⟨P, hP1, hP2, fun x hx y hy => ?_, h2, h3, h4, hS'⟩
  have h := hL x hx y hy
  constructor
  · have h2 : y - x = (P y - P x) - ((P y - y) - (P x - x)) := by ring
    have h3 := norm_sub_le (P y - P x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith
  · have h2 : P y - P x = (y - x) + ((P y - y) - (P x - x)) := by ring
    have h3 := norm_add_le (y - x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith [norm_nonneg (y - x)]

/-- The section. -/
theorem sec_section (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (pr b P : ℂ → ℂ)
    (hpr : ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hb : ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (hP1 : ∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z) (hP2 : ∀ z ∈ (Γ₀ : Set ℂ), P z = z)
    (hPl : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ ∧ ‖P y - P x‖ ≤ 2 * ‖y - x‖)
    (hPb : BijOn P (ball 0 1) (ball 0 1)) (hPi : InjOn P (closedBall 0 1))
    (hPs : SurjOn P (sphere 0 1) (sphere 0 1)) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), P z ∈ closedBall (0 : ℂ) 1 → v (P z) = b z := by
  have hcompl : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hsurj : SurjOn P (closedBall 0 1) (closedBall 0 1) := by
    intro y hy
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h | h
    · obtain ⟨x, hx, rfl⟩ := hPb.2.2 (mem_ball_zero_iff.2 h)
      exact ⟨x, ball_subset_closedBall hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hPs (mem_sphere_zero_iff_norm.2 h)
      exact ⟨x, sphere_subset_closedBall hx, rfl⟩
  set θ : ℂ → ℂ := Function.invFunOn P (closedBall 0 1) with hθ
  have hθm : ∀ y ∈ closedBall (0 : ℂ) 1, θ y ∈ closedBall (0 : ℂ) 1 := fun y hy =>
    Function.invFunOn_mem (hsurj hy)
  have hθe : ∀ y ∈ closedBall (0 : ℂ) 1, P (θ y) = y := fun y hy =>
    Function.invFunOn_eq (hsurj hy)
  have hθΓ : ∀ y ∈ closedBall (0 : ℂ) 1, y ∉ (Γ₀ : Set ℂ) → θ y ∉ (Γ₀ : Set ℂ) :=
    fun y hy hy' h => by
      have h1 := hθe y hy
      rw [hP2 _ h] at h1
      exact hy' (h1 ▸ h)
  have hθP : ∀ z ∈ closedBall (0 : ℂ) 1, P z ∈ closedBall (0 : ℂ) 1 → θ (P z) = z :=
    fun z hz hz' => hPi (hθm _ hz') hz (hθe _ hz')
  have hθc : ContinuousOn θ (closedBall 0 1) := by
    refine LipschitzOnWith.continuousOn (K := 2) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    have h := (hPl _ (hθm y hy) _ (hθm x hx)).1
    rw [hθe x hx, hθe y hy] at h
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    linarith
  obtain ⟨pe, hpes, hpee⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ pr hpr
  obtain ⟨be, hbes, hbee⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ b hb
  have hsm : ContDiffOn ℝ ∞ (fun y => b (θ y)) (closedBall 0 1 \ (Γ₀ : Set ℂ)) := by
    intro y hy
    set x := θ y with hx
    have hxm : x ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨hθm y hy.1, hθΓ y hy.1 hy.2⟩
    have hpx : pe x = y := by rw [hpee hxm, ← hP1 x hxm.2, hθe y hy.1]
    have hps : ContDiffAt ℝ ∞ pe x := hpes.contDiffAt (hcompl.mem_nhds hxm.2)
    have hnear : ‖fderiv ℝ pe x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
      have hc : ContinuousAt (fderiv ℝ pe) x :=
        (hpes.continuousOn_fderiv_of_isOpen hcompl (by simp)).continuousAt (hcompl.mem_nhds hxm.2)
      refine ContinuousWithinAt.closure_le (sec_mem_closure hxm)
        ((hc.sub continuousAt_const).norm.continuousWithinAt) continuousWithinAt_const
        fun z hz => ?_
      have : pe =ᶠ[𝓝 z] pr := by
        filter_upwards [hO.mem_nhds hz] with q hq
        exact hpee ⟨ball_subset_closedBall hq.1, hq.2⟩
      show ‖fderiv ℝ pe z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2
      rw [this.fderiv_eq]; exact hd z hz
    have hbij := (sec_near_id hnear).2
    let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ pe x)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
    have he : HasFDerivAt pe (e : ℂ →L[ℝ] ℂ) x := by
      have : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ pe x := by ext v; rfl
      rw [this]; exact (hps.differentiableAt (by simp)).hasFDerivAt
    have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    set L := hps.localInverse he hn with hLdef
    have hLs : ContDiffAt ℝ ∞ L y := hpx ▸ hps.to_localInverse he hn
    have hLy : L y = x := hpx ▸ hps.localInverse_apply_image he hn
    have hLe : ∀ᶠ q in 𝓝 x, L (pe q) = q :=
      (hps.hasStrictFDerivAt' he hn).eventually_left_inverse
    have hbL : ContDiffAt ℝ ∞ (fun q => be (L q)) y :=
      ContDiffAt.comp y (hLy ▸ hbes.contDiffAt (hcompl.mem_nhds hxm.2)) hLs
    refine hbL.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · have ht : Tendsto θ (𝓝[closedBall 0 1 \ (Γ₀ : Set ℂ)] y) (𝓝 x) :=
        ((hθc y hy.1).mono diff_subset).tendsto
      filter_upwards [ht.eventually hLe, self_mem_nhdsWithin] with q hq hqm
      have hqm' : θ q ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨hθm q hqm.1, hθΓ q hqm.1 hqm.2⟩
      rw [hpee hqm', ← hP1 _ hqm'.2, hθe q hqm.1] at hq
      show b (θ q) = be (L q)
      rw [hq, hbee hqm']
    · show b (θ y) = be (L y)
      rw [hLy, hbee hxm]
  obtain ⟨v, hv, hve⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ _ hsm
  refine ⟨v, hv, fun z hz hPz => ?_⟩
  have hPzΓ : P z ∉ (Γ₀ : Set ℂ) := fun h => hz.2 (by
    have h1 : P (P z) = P z := hP2 _ h
    have := hPi hPz hz.1 h1
    rwa [this] at h)
  rw [hve ⟨hPz, hPzΓ⟩]
  show b (θ (P z)) = b z
  rw [hθP z hz.1 hPz]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem sec_ccwLoop_add_one (t : ℝ) : ccwLoop 1 (t + 1) = ccwLoop 1 t := by
  have h : ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
  simp only [ccwLoop]
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem sec_hasDerivAt_ccwLoop (t : ℝ) :
    HasDerivAt (ccwLoop 1) (2 * π * Complex.I * ccwLoop 1 t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I) (2 * π * Complex.I) t := by
    have h := ((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
    simpa using h
  have h2 := h1.cexp.const_mul ((1 : ℝ) : ℂ)
  refine h2.congr_deriv ?_
  simp only [ccwLoop]; ring

theorem sec_contDiff_ccwLoop : ContDiff ℝ ∞ (ccwLoop 1) := by
  unfold ccwLoop
  exact contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)

/-- BDRY: real fibres cover a uniform neighbourhood of the boundary loop in the parameter disk. -/
theorem exists_real_fibre_preimage_of_lift_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : ℂ → E) (ρ : ℝ) (he : ContDiff ℝ ∞ e)
    (hinj : InjOn e (ball 0 ρ)) (himm : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ e z))
    (c : ℝ) (hc : 0 < c) (Φ : ℂ × ℂ → E)
    (hΦ : ∀ t b : ℝ, |b| < c → ContDiffAt ℝ ∞ Φ (ccwLoop 1 t, (b : ℂ)) ∧
      Function.Injective (fderiv ℝ Φ (ccwLoop 1 t, (b : ℂ))))
    (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hgΦ : ∀ t b : ℝ, |b| < c → g (t, b) ∈ ball (0 : ℂ) ρ ∧
      Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (s : ℝ) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, ∀ y : ℂ, dist y (g (t, 0)) < κ →
      ∃ t' b : ℝ, |t' - t| < s ∧ |b| < s ∧ |b| < c ∧ g (t', b) = y := by
  have hper : ∀ t b : ℝ, |b| < c → g (t + 1, b) = g (t, b) := fun t b hb => by
    refine hinj (hgΦ _ _ hb).1 (hgΦ _ _ hb).1 ?_
    rw [← (hgΦ _ _ hb).2, ← (hgΦ _ _ hb).2, sec_ccwLoop_add_one]
  have hc0 : |(0 : ℝ)| < c := by simpa using hc
  -- local openness
  have hopen : ∀ t : ℝ, map g (𝓝 (t, 0)) = 𝓝 (g (t, 0)) := by
    intro t
    have hg0 := (hgΦ t 0 hc0).1
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isOpen_ball _ hg0
    have hKρ : closedBall (g (t, 0)) (r / 2) ⊆ ball (0 : ℂ) ρ :=
      (closedBall_subset_ball (by linarith)).trans hrb
    obtain ⟨q, hq, -, hqe⟩ := exists_contDiff_hasCompactSupport_leftInverse_of_injOn e he _
      (isCompact_closedBall (g (t, 0)) (r / 2)) (hinj.mono hKρ) fun z hz => himm z (hKρ hz)
    set X : ℝ × ℝ → ℂ × ℂ := fun p => (ccwLoop 1 p.1, (p.2 : ℂ)) with hX
    have hXs : ContDiff ℝ ∞ X := (sec_contDiff_ccwLoop.comp contDiff_fst).prodMk
      (Complex.ofRealCLM.contDiff.comp contDiff_snd)
    have hnb : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), |p.2| < c ∧ g p ∈ closedBall (g (t, 0)) (r / 2) := by
      refine (continuous_snd.abs.continuousAt.eventually_lt continuousAt_const (by simpa using hc)).and
        (hg.continuousAt.eventually_mem (closedBall_mem_nhds _ (by linarith)))
    have hev : g =ᶠ[𝓝 (t, 0)] fun p => q (Φ (X p)) := by
      filter_upwards [hnb] with p hp
      have h1 := (hgΦ p.1 p.2 hp.1).2
      show g p = q (Φ (ccwLoop 1 p.1, (p.2 : ℂ)))
      rw [h1, hqe _ hp.2]
    have hΦ0 := hΦ t 0 hc0
    have hX0 : X (t, 0) = (ccwLoop 1 t, ((0 : ℝ) : ℂ)) := rfl
    have hgs : ContDiffAt ℝ ∞ g (t, 0) := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact hq.contDiffAt.comp (t, (0 : ℝ))
        (ContDiffAt.comp (t, (0 : ℝ)) (g := Φ) (f := X) (by rw [hX0]; exact hΦ0.1) hXs.contDiffAt)
    have hstr : HasStrictFDerivAt g (fderiv ℝ g (t, 0)) (t, 0) :=
      hgs.hasStrictFDerivAt (by simp)
    -- derivative of X
    have hXd : HasFDerivAt X (((2 * π * Complex.I * ccwLoop 1 t) •
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))).prod
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) (t, 0) := by
      refine HasFDerivAt.prodMk ?_ (Complex.ofRealCLM.hasFDerivAt.comp _ hasFDerivAt_snd)
      have h := (sec_hasDerivAt_ccwLoop t).hasFDerivAt.comp (t, (0 : ℝ))
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ))))
      refine h.congr_fderiv ?_
      ext <;> simp
    have hcomp : (fderiv ℝ e (g (t, 0))).comp (fderiv ℝ g (t, 0)) =
        (fderiv ℝ Φ (X (t, 0))).comp (fderiv ℝ X (t, 0)) := by
      have h1 : (fun p => e (g p)) =ᶠ[𝓝 (t, 0)] fun p => Φ (X p) := by
        filter_upwards [hnb] with p hp using ((hgΦ p.1 p.2 hp.1).2).symm
      rw [← fderiv_comp (t, (0 : ℝ)) (he.differentiable (by simp) _)
        (hgs.differentiableAt (by simp)),
        ← fderiv_comp (t, (0 : ℝ)) (g := Φ) (by rw [hX0]; exact hΦ0.1.differentiableAt (by simp))
          (hXs.differentiable (by simp) _)]
      exact h1.fderiv_eq
    have hinjg : Function.Injective (fderiv ℝ g (t, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 := DFunLike.congr_fun hcomp v
      simp only [ContinuousLinearMap.comp_apply, hv, map_zero] at h1
      have h2 := hΦ0.2 (a₁ := fderiv ℝ X (t, 0) v) (a₂ := 0) (by rw [map_zero]; exact h1.symm)
      rw [hXd.fderiv] at h2
      have h3 := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Complex.ofRealCLM_apply, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, mul_eq_zero,
        Complex.ofReal_eq_zero] at h3 h4
      have hne : ccwLoop 1 t ≠ 0 := by simp [ccwLoop, Complex.exp_ne_zero]
      have h5 : v.1 = 0 := by
        rcases h3 with h3 | h3
        · exfalso
          rcases h3 with h3 | h3
          · rcases h3 with h3 | h3
            · rcases h3 with h3 | h3
              · norm_num at h3
              · exact Real.pi_ne_zero h3
            · exact Complex.I_ne_zero h3
          · exact hne h3
        · exact h3
      exact Prod.ext h5 h4
    have hsurj : LinearMap.range (fderiv ℝ g (t, 0) : ℝ × ℝ →ₗ[ℝ] ℂ) = ⊤ := by
      refine LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ g (t, 0) : ℝ × ℝ →ₗ[ℝ] ℂ)) ?_).1 hinjg)
      simp [Complex.finrank_real_complex]
    exact hstr.map_nhds_eq_of_surj hsurj
  -- local statement
  have hloc : ∀ t : ℝ, ∃ κ > 0, ∃ η > 0, ∀ τ ∈ ball t η, ∀ y : ℂ, dist y (g (τ, 0)) < κ →
      ∃ t' b : ℝ, |t' - τ| < s ∧ |b| < s ∧ |b| < c ∧ g (t', b) = y := by
    intro t
    have hm : 0 < min (s / 2) c := by positivity
    have hU : ball t (s / 2) ×ˢ ball (0 : ℝ) (min (s / 2) c) ∈ 𝓝 (t, (0 : ℝ)) :=
      prod_mem_nhds (ball_mem_nhds _ (by positivity)) (ball_mem_nhds _ hm)
    have h1 := image_mem_map (m := g) hU
    rw [hopen t] at h1
    obtain ⟨κ, hκ, hκs⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1
      (hg.comp (continuous_id.prodMk continuous_const) : Continuous fun τ : ℝ => g (τ, 0)) t
      (κ / 2) (by positivity)
    refine ⟨κ / 2, by positivity, min η (s / 2), by positivity, fun τ hτ y hy => ?_⟩
    have h2 := hηc τ ((mem_ball.1 hτ).trans_le (min_le_left _ _))
    have h3 : y ∈ ball (g (t, 0)) κ := by
      have := dist_triangle y (g (τ, 0)) (g (t, 0))
      have h2' : dist (g (τ, 0)) (g (t, 0)) < κ / 2 := h2
      rw [mem_ball]; linarith
    obtain ⟨⟨t', b⟩, ⟨ht', hb⟩, rfl⟩ := hκs h3
    have h4 : |t' - t| < s / 2 := by simpa [Real.dist_eq] using ht'
    have h5 : |τ - t| < s / 2 := by
      have := (mem_ball.1 hτ).trans_le (min_le_right _ _); rwa [Real.dist_eq] at this
    have h6 : |b| < min (s / 2) c := by simpa [Real.dist_eq] using hb
    refine ⟨t', b, ?_, ?_, h6.trans_le (min_le_right _ _), rfl⟩
    · rw [abs_lt] at *; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    · linarith [h6.trans_le (min_le_left _ _)]
  choose κ hκ η hη hloc using hloc
  obtain ⟨F, -, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhds_subcover
    (fun t => ball t (η t)) fun t _ => ball_mem_nhds _ (hη t)
  have hFne : F.Nonempty := by
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 (hF ⟨le_rfl, zero_le_one⟩); exact ⟨t, ht⟩
  refine ⟨F.inf' hFne κ, (Finset.lt_inf'_iff _).2 fun t _ => hκ t, fun t y hy => ?_⟩
  -- integer translations
  have hperZ : ∀ (m : ℤ) (t b : ℝ), |b| < c → g (t + m, b) = g (t, b) := by
    intro m t b hb
    have hp : Function.Periodic (fun t => g (t, b)) 1 := fun t => hper t b hb
    simpa using hp.int_mul m t
  have hfr : Int.fract t ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨t₀, ht₀, hmem⟩ := mem_iUnion₂.1 (hF hfr)
  have ht : Int.fract t + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
  have hy' : dist y (g (Int.fract t, 0)) < κ t₀ := by
    rw [← hperZ ⌊t⌋ (Int.fract t) 0 hc0, ht]
    exact hy.trans_le (Finset.inf'_le _ ht₀)
  obtain ⟨t', b, h1, h2, h3, h4⟩ := hloc t₀ _ hmem y hy'
  refine ⟨t' + ⌊t⌋, b, ?_, h2, h3, by rw [hperZ _ _ _ h3, h4]⟩
  have : t' + (⌊t⌋ : ℝ) - t = t' - Int.fract t := by rw [Int.fract]; ring
  rwa [this]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem sec_ccwLoop_lip (t t' : ℝ) : ‖ccwLoop 1 t' - ccwLoop 1 t‖ ≤ 2 * π * |t' - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := ccwLoop 1)
    (f' := fun t => 2 * π * Complex.I * ccwLoop 1 t) (C := 2 * π)
    (fun x _ => (sec_hasDerivAt_ccwLoop x).hasDerivWithinAt) (fun x _ => ?_)
    (mem_univ t) (mem_univ t')
  · simpa [Real.norm_eq_abs] using h
  · have := mem_sphere_zero_iff_norm.1 (sec_ccwLoop_mem x)
    rw [norm_mul, this]
    simp [abs_of_pos Real.pi_pos]

theorem exists_graph_param_of_close_graphChart_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (u₀ : ℂ → V 1)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)))
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ U : ℂ → V 1,
      ContDiffOn ℝ ∞ U (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖U z - u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ U z - fderiv ℝ u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖) →
      (∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k U z‖ ≤ K * ‖u₀ z‖) →
      (∃ c₁ c₀ : ℝ → ℂ, (∀ t, c₁ t ∈ ball (0 : ℂ) ρ ∧ U (ccwLoop 1 t) = e (c₁ t)) ∧
        (∀ t, c₀ t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c₀ t)) ∧
        ∀ t, dist (c₁ t) (c₀ t) < κ₁) →
      ∃ (v : ℂ → ℂ) (pr : ℂ → ℂ), ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧
        (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
        BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), DifferentiableAt ℝ pr z ∧
          Function.Bijective (fderiv ℝ pr z) ∧ Φ (pr z, v (pr z)) = U z) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ < c ∧
          ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K' := by
  obtain ⟨g, hg, hgΦ⟩ := hlift
  obtain ⟨hes, -, -, heinj, heimm⟩ := he
  obtain ⟨hc, R, hR, hsm, hbij, hΦ0, -, -⟩ := id hΦ
  obtain ⟨s₀, hs₀, KL, hL⟩ :=
    exists_fibre_coordinates_of_close_graphChart H hH e ρ Γ₀ hΓ₀ u₀ c Φ hΦ β hβ K
  obtain ⟨K', hI⟩ := exists_section_of_close_param Γ₀ hΓ₀ β hβ KL
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z => cylWeight Γ₀ z ^ β)
    ((sec_cylWeight_continuous Γ₀).continuousOn.rpow_const fun _ _ => Or.inr hβ.le)
  set W' := max 1 W with hW'
  have hwW : ∀ z ∈ closedBall (0 : ℂ) 1, cylWeight Γ₀ z ^ β ≤ W' := fun z hz => by
    have := hW z hz; rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_right _ _))
  have hsphΓ : ∀ t : ℝ, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := fun t => by
    have h1 := sec_ccwLoop_mem t
    refine ⟨sphere_subset_closedBall h1, fun h2 => ?_⟩
    have h3 := mem_ball_zero_iff.1 (hΓ₀ h2)
    rw [mem_sphere_zero_iff_norm.1 h1] at h3; exact lt_irrefl _ h3
  obtain ⟨m, hm, hmw⟩ : ∃ m > 0, ∀ t : ℝ, m ≤ cylWeight Γ₀ (ccwLoop 1 t) := by
    obtain ⟨x, hx, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
      ⟨_, sec_ccwLoop_mem 0⟩ (sec_cylWeight_continuous Γ₀).continuousOn
    obtain ⟨t₀, rfl⟩ := sec_exists_ccwLoop hx
    exact ⟨_, sec_cylWeight_pos (hsphΓ t₀).2, fun t => hmin (sec_ccwLoop_mem t)⟩
  have hOo : IsOpen ((ball (0 : ℂ) R \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c) :=
    (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball
  obtain ⟨κB, hκB, hB⟩ := exists_real_fibre_preimage_of_lift e ρ hes heinj heimm c hc Φ
    (fun t b hb => by
      have h1 : ccwLoop 1 t ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) :=
        ⟨closedBall_subset_ball hR (hsphΓ t).1, (hsphΓ t).2⟩
      have h2 : (b : ℂ) ∈ ball (0 : ℂ) c := by
        rw [mem_ball_zero_iff, Complex.norm_real]; exact hb
      exact ⟨hsm.contDiffAt (hOo.mem_nhds ⟨h1, h2⟩), (hbij _ h1 _ h2).2.1⟩)
    g hg hgΦ (min s₀ (s₀ * m / (2 * π))) (by positivity)
  refine ⟨K', fun κ hκ => ?_⟩
  obtain ⟨κ₂, hκ₂, hI⟩ := hI (min κ (c / (2 * W'))) (by positivity)
  obtain ⟨κ₃, hκ₃, hL⟩ := hL κ₂ hκ₂
  refine ⟨min κ₃ κB, lt_min hκ₃ hκB, fun U hU hcl hbd hloop => ?_⟩
  obtain ⟨pr, b, hpr, hb, hsol, hsmall, hhigh⟩ := hL U hU (fun z hz => by
    have hw : 0 ≤ cylWeight Γ₀ z ^ β := Real.rpow_nonneg (sec_cylWeight_pos hz.2).le _
    have : min κ₃ κB * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ≤ κ₃ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hw) (norm_nonneg _)
    exact ⟨(hcl z hz).1.trans this, (hcl z hz).2.trans this⟩) hbd
  obtain ⟨c₁, c₀, hc₁, hc₀, hcc⟩ := hloop
  have hbdry : ∀ t : ℝ, ‖pr (ccwLoop 1 t)‖ = 1 ∧ (b (ccwLoop 1 t)).im = 0 := by
    intro t
    have h0 := hgΦ t 0 (by simpa using hc)
    have h1 : g (t, 0) = c₀ t := by
      refine heinj h0.1 (hc₀ t).1 ?_
      rw [← h0.2, ← (hc₀ t).2, ← hΦ0 _ (hsphΓ t)]; simp
    obtain ⟨t', y, ht', hy, hyc, hgy⟩ := hB t (c₁ t)
      (by rw [h1]; exact (hcc t).trans_le (min_le_right _ _))
    have h2 : Φ (ccwLoop 1 t', (y : ℂ)) = U (ccwLoop 1 t) := by
      rw [(hgΦ t' y hyc).2, hgy, (hc₁ t).2]
    have h3 : ‖ccwLoop 1 t' - ccwLoop 1 t‖ ≤ s₀ * cylWeight Γ₀ (ccwLoop 1 t) := by
      refine (sec_ccwLoop_lip t t').trans ?_
      have h4 : |t' - t| ≤ s₀ * m / (2 * π) := ht'.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h4
      have h5 := mul_le_mul_of_nonneg_left (hmw t) hs₀.le
      linarith
    obtain ⟨h6, h7⟩ := (hsol _ (hsphΓ t)).2.2 (ccwLoop 1 t') (y : ℂ) h3
      (by rw [Complex.norm_real]; exact hy.le.trans (min_le_left _ _)) h2
    rw [← h6, ← h7]
    exact ⟨mem_sphere_zero_iff_norm.1 (sec_ccwLoop_mem t'), Complex.ofReal_im y⟩
  obtain ⟨v, hv, hvr, hbp, hvb, hve⟩ := hI pr b hpr hb hsmall hhigh hbdry
  have hOS : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
    diff_subset_diff_left ball_subset_closedBall
  have hO1 : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  refine ⟨v, pr, hv, hvr, hbp, fun z hz => ⟨?_, (hvb z hz).1, ?_⟩, fun z hz => ?_⟩
  · exact ((hpr.mono hOS).contDiffAt (hO1.mem_nhds hz)).differentiableAt (by simp)
  · rw [(hvb z hz).2]; exact (hsol z (hOS hz)).2.1
  · obtain ⟨h1, h2, h3⟩ := hve z hz
    have hw : 0 ≤ cylWeight Γ₀ z ^ β := Real.rpow_nonneg (sec_cylWeight_pos hz.2).le _
    have h4 := mul_le_mul_of_nonneg_right (min_le_left κ (c / (2 * W'))) hw
    refine ⟨?_, h1.trans h4, h2.trans h4, h3⟩
    calc ‖v z‖ ≤ c / (2 * W') * W' := h1.trans (mul_le_mul (min_le_right _ _)
          (hwW z (hOS hz).1) hw (by positivity))
      _ = c / 2 := by
          have : W' ≠ 0 := (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
          field_simp
      _ < c := by linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (u₀ : ℂ → V 1)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)))
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ U : ℂ → V 1,
      ContDiffOn ℝ ∞ U (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖U z - u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ U z - fderiv ℝ u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖) →
      (∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k U z‖ ≤ K * ‖u₀ z‖) →
      (∃ c₁ c₀ : ℝ → ℂ, (∀ t, c₁ t ∈ ball (0 : ℂ) ρ ∧ U (ccwLoop 1 t) = e (c₁ t)) ∧
        (∀ t, c₀ t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c₀ t)) ∧
        ∀ t, dist (c₁ t) (c₀ t) < κ₁) →
      ∃ (v : ℂ → ℂ) (pr : ℂ → ℂ), ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧
        (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
        BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), DifferentiableAt ℝ pr z ∧
          Function.Bijective (fderiv ℝ pr z) ∧ Φ (pr z, v (pr z)) = U z) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ < c ∧
          ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K' :=
  exists_graph_param_of_close_graphChart_aux H hH e ρ he Γ₀ hΓ₀ u₀ c Φ hΦ hlift β hβ K
