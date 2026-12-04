-- Prove2me | solution 1 for FiniteEnergyPlane.exists_fderiv_ne_zero_notMem_submodule_of_not_subset
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T15:59:59.064857+00:00
-- url     : https://prove2.me/submissions/9c30ff07-0166-4b75-b567-be6eca78afc7

import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

set_option maxHeartbeats 1000000 in
theorem exists_fderiv_ne_zero_notMem_submodule_of_not_subset_aux {F : Type*}
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (L : Submodule ℝ F)
    (htr : ∀ y ∈ L, ∀ v ∈ L, J y v ∈ L → v = 0) {U : Set ℂ} (hU : IsOpen U)
    (hD : ¬ closedBall (0 : ℂ) 1 ⊆ U) {u : ℂ → F} (hu : ContDiffOn ℝ 1 u (U ∩ closedBall 0 1))
    (hhol : ∀ z ∈ U ∩ ball 0 1, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    {x : F} (hx : x ∈ u '' (U ∩ closedBall 0 1))
    (hfib : IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' {x})) {η : ℝ} (hη : 0 < η) :
    ∃ z ∈ U ∩ ball 0 1, ‖u z - x‖ < η ∧ fderiv ℝ u z ≠ 0 ∧ u z ∉ L := by
  set Ω := U ∩ closedBall (0 : ℂ) 1 with hΩ
  set B := ball (0 : ℂ) 1 with hB
  have hV : IsOpen (U ∩ B) := hU.inter isOpen_ball
  have hVΩ : U ∩ B ⊆ Ω := inter_subset_inter_right _ ball_subset_closedBall
  have hLc : IsClosed (L : Set F) := L.closed_of_finiteDimensional
  have hAt : ∀ z ∈ U ∩ B, ContDiffAt ℝ 1 u z := fun z hz =>
    hu.contDiffAt (mem_of_superset (hV.mem_nhds hz) hVΩ)
  by_contra hcon
  push_neg at hcon
  -- derivative of a map that takes values in `L` near `z`
  have hdirL : ∀ z ∈ U ∩ B, (∀ᶠ w in 𝓝 z, u w ∈ L) → ∀ v : ℂ, fderiv ℝ u z v ∈ L := by
    intro z hz hev v
    have hd : HasFDerivAt u (fderiv ℝ u z) z :=
      ((hAt z hz).differentiableAt (by norm_num)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hcomp : HasDerivAt (fun t : ℝ => u (z + t • v)) (fderiv ℝ u z v) 0 := by
      have hd' : HasFDerivAt u (fderiv ℝ u z) (z + (0 : ℝ) • v) := by simpa using hd
      exact hd'.comp_hasDerivAt (0 : ℝ) hline
    have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), u (z + t • v) ∈ L := by
      have hc : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
        simpa using hline.continuousAt.tendsto
      exact hc.eventually hev
    rw [hasDerivAt_iff_tendsto_slope] at hcomp
    refine hLc.mem_of_tendsto hcomp ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev'] with t ht
    rw [slope_def_module]
    refine L.smul_mem _ (L.sub_mem ht ?_)
    have : u (z + (0 : ℝ) • v) ∈ L := hev'.self_of_nhds
    simpa using this
  -- the derivative vanishes where `u` is `η`-close to `x`
  have hzero : ∀ z ∈ U ∩ B, ‖u z - x‖ < η → fderiv ℝ u z = 0 := by
    intro z hz hzx
    by_contra hne
    have hcd : ContinuousAt (fderiv ℝ u) z := ((hAt z hz).fderiv_right (m := 0) (by norm_num)).continuousAt
    have hcu : ContinuousAt u z := (hAt z hz).continuousAt
    have hev : ∀ᶠ w in 𝓝 z, u w ∈ L := by
      have h1 : ∀ᶠ w in 𝓝 z, fderiv ℝ u w ≠ 0 := hcd.eventually_ne hne
      have h2 : ∀ᶠ w in 𝓝 z, ‖u w - x‖ < η :=
        (hcu.sub continuousAt_const).norm.eventually (gt_mem_nhds hzx)
      filter_upwards [h1, h2, hV.mem_nhds hz] with w hw1 hw2 hw3
      exact hcon w hw3 hw2 hw1
    have huz : u z ∈ L := hev.self_of_nhds
    have h1 := hdirL z hz hev 1
    have hI := hdirL z hz hev Complex.I
    rw [hhol z hz] at hI
    have h0 : fderiv ℝ u z 1 = 0 := htr (u z) huz _ h1 hI
    have hI0 : fderiv ℝ u z Complex.I = 0 := by rw [hhol z hz, h0, map_zero]
    apply hne
    ext1 w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [hw, map_add, map_smul, map_smul, h0, hI0]
    simp
  -- local constancy near the fiber
  set P := Ω ∩ u ⁻¹' {x} with hP
  have hloc : ∀ z ∈ P, ∃ ε > 0, ∀ w ∈ ball z ε ∩ closedBall 0 1, w ∈ P := by
    intro z hzP
    have hzΩ : z ∈ Ω := hzP.1
    have hcw : ContinuousWithinAt u Ω z := hu.continuousOn z hzΩ
    have h1 : ∀ᶠ w in 𝓝[Ω] z, ‖u w - x‖ < η := by
      have hz' : u z = x := hzP.2
      have h := Metric.tendsto_nhds.1 hcw η hη
      filter_upwards [h] with w hw
      rwa [dist_eq_norm, hz'] at hw
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨ε₁, hε₁, hε₁'⟩ := h1
    obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.isOpen_iff.1 hU z hzΩ.1
    set ε := min ε₁ ε₂ with hε
    have hε0 : 0 < ε := lt_min hε₁ hε₂
    have hεU : ball z ε ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hε₂'
    have hclose : ∀ w ∈ ball z ε ∩ closedBall 0 1, ‖u w - x‖ < η := fun w hw =>
      hε₁' (ball_subset_ball (min_le_left _ _) hw.1) ⟨hεU hw.1, hw.2⟩
    set W := ball z ε ∩ B with hW
    have hWo : IsOpen W := isOpen_ball.inter isOpen_ball
    have hWc : Convex ℝ W := (convex_ball z ε).inter (convex_ball 0 1)
    have hWV : W ⊆ U ∩ B := fun w hw => ⟨hεU hw.1, hw.2⟩
    have hWd : DifferentiableOn ℝ u W := fun w hw =>
      ((hAt w (hWV hw)).differentiableAt (by norm_num)).differentiableWithinAt
    have hW0 : ∀ w ∈ W, fderivWithin ℝ u W w = 0 := fun w hw => by
      rw [fderivWithin_of_isOpen hWo hw]
      exact hzero w (hWV hw) (hclose w ⟨hw.1, ball_subset_closedBall hw.2⟩)
    -- every point of `ball z ε ∩ D` is a limit of points `(1 - t) w` of `W`
    have happrox : ∀ w ∈ ball z ε ∩ closedBall 0 1, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ((1 - t : ℝ) : ℂ) * w ∈ W := by
      intro w hw
      have hwn : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw.2
      have hd : dist w z < ε := hw.1
      have hc : Tendsto (fun t : ℝ => dist (((1 - t : ℝ) : ℂ) * w) z) (𝓝 0) (𝓝 (dist w z)) := by
        have : Continuous (fun t : ℝ => dist (((1 - t : ℝ) : ℂ) * w) z) := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually (gt_mem_nhds hd)),
        Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht1 ht2
      refine ⟨ht1, ?_⟩
      rw [hB, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [ht2.2])]
      nlinarith [ht2.1, ht2.2, norm_nonneg w]
    have hlim : ∀ w ∈ ball z ε ∩ closedBall 0 1,
        Tendsto (fun t : ℝ => u (((1 - t : ℝ) : ℂ) * w)) (𝓝[>] 0) (𝓝 (u w)) := by
      intro w hw
      have hwΩ : w ∈ Ω := ⟨hεU hw.1, hw.2⟩
      have hp : Tendsto (fun t : ℝ => ((1 - t : ℝ) : ℂ) * w) (𝓝[>] 0) (𝓝[Ω] w) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous (fun t : ℝ => ((1 - t : ℝ) : ℂ) * w) := by fun_prop
          have h := this.tendsto 0
          simp only [sub_zero, Complex.ofReal_one, one_mul] at h
          exact h.mono_left nhdsWithin_le_nhds
        · filter_upwards [happrox w hw] with t ht using hVΩ (hWV ht)
      exact (hu.continuousOn w hwΩ).tendsto.comp hp
    -- a reference point of `W`
    obtain ⟨t₀, ht₀⟩ := (happrox z ⟨mem_ball_self hε0, hzΩ.2⟩).exists
    have hconst : ∀ w ∈ ball z ε ∩ closedBall 0 1, u w = u (((1 - t₀ : ℝ) : ℂ) * z) := by
      intro w hw
      refine tendsto_nhds_unique (hlim w hw) (tendsto_const_nhds.congr' ?_)
      filter_upwards [happrox w hw] with t ht
      exact hWc.is_const_of_fderivWithin_eq_zero hWd hW0 ht₀ ht
    refine ⟨ε, hε0, fun w hw => ⟨⟨hεU hw.1, hw.2⟩, ?_⟩⟩
    show u w = x
    rw [hconst w hw, ← hconst z ⟨mem_ball_self hε0, hzΩ.2⟩]
    exact hzP.2
  choose ε hε hεP using hloc
  set W := ⋃ (z) (hz : z ∈ P), ball z (ε z hz) with hW
  have hWo : IsOpen W := isOpen_iUnion fun z => isOpen_iUnion fun hz => isOpen_ball
  have hPW : P ⊆ W := fun z hz => mem_iUnion₂.2 ⟨z, hz, mem_ball_self (hε z hz)⟩
  have hWP : W ∩ closedBall 0 1 ⊆ P := by
    rintro w ⟨hw, hwD⟩
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hw
    exact hεP z hz w ⟨hwz, hwD⟩
  have hPc : IsClosed P := hfib.isClosed
  obtain ⟨z₀, hz₀, hz₀x⟩ := hx
  have hz₀P : z₀ ∈ P := ⟨hz₀, hz₀x⟩
  have hpre := (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hsub : closedBall (0 : ℂ) 1 ⊆ P := by
    by_contra hns
    obtain ⟨w, hwD, hwP⟩ := not_subset.1 hns
    obtain ⟨y, hyD, hyW, hyP⟩ := hpre W Pᶜ hWo hPc.isOpen_compl
      (fun y hy => by
        by_cases hyP : y ∈ P
        · exact Or.inl (hPW hyP)
        · exact Or.inr hyP)
      ⟨z₀, hz₀.2, hPW hz₀P⟩ ⟨w, hwD, hwP⟩
    exact hyP (hWP ⟨hyW, hyD⟩)
  exact hD (fun w hw => (hsub hw).1.1)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (J : F → F →L[ℝ] F) (L : Submodule ℝ F)
    (htr : ∀ y ∈ L, ∀ v ∈ L, J y v ∈ L → v = 0) {U : Set ℂ} (hU : IsOpen U)
    (hD : ¬ closedBall (0 : ℂ) 1 ⊆ U) {u : ℂ → F} (hu : ContDiffOn ℝ 1 u (U ∩ closedBall 0 1))
    (hhol : ∀ z ∈ U ∩ ball 0 1, fderiv ℝ u z Complex.I = J (u z) (fderiv ℝ u z 1))
    {x : F} (hx : x ∈ u '' (U ∩ closedBall 0 1))
    (hfib : IsCompact (U ∩ closedBall 0 1 ∩ u ⁻¹' {x})) {η : ℝ} (hη : 0 < η) :
    ∃ z ∈ U ∩ ball 0 1, ‖u z - x‖ < η ∧ fderiv ℝ u z ≠ 0 ∧ u z ∉ L :=
  exists_fderiv_ne_zero_notMem_submodule_of_not_subset_aux J L htr hU hD hu hhol hx hfib hη
