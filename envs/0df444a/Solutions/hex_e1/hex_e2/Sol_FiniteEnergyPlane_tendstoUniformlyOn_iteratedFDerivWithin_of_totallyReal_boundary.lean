-- Prove2me | solution 1 for FiniteEnergyPlane.tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:33:47.941918+00:00
-- url     : https://prove2.me/submissions/6155bdb1-b164-40c9-af96-f3fce2958f6c

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic
import Theorems.hex_47.hex_0b.Thm_FiniteEnergyPlane_exists_bound_iteratedFDerivWithin_near_totallyReal_boundary
import Theorems.hex_3f.hex_3f.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_of_norm_fderiv_le
import Theorems.hex_78.hex_1d.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_totallyReal_boundary
import Theorems.hex_c6.hex_5f.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin
import Mathlib.Topology.MetricSpace.Thickening



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

set_option maxHeartbeats 1000000 in
theorem tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (u : ℕ → ℂ → E) (v : ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (u ν))
    (hmaps : ∀ ν, Set.MapsTo (u ν) (closedBall 0 1) O)
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1, u ν z ∈ f '' K)
    (hvO : Set.MapsTo v (closedBall 0 1) O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1))
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) z‖ ≤ C) (m : ℕ) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
    TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (u ν) (closedBall 0 1))
      (iteratedFDerivWithin ℝ m v (closedBall 0 1)) atTop (closedBall 0 1) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hDc : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hDi : (interior (closedBall (0 : ℂ) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩
  have hDu : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) := uniqueDiffOn_convex (convex_closedBall _ _) hDi
  have htop : ∀ a : ℕ, ((a : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun a => by
    exact_mod_cast (le_top : (a : ℕ∞) ≤ ⊤)
  have hus : ∀ ν, ContDiffOn ℝ ∞ (u ν) (closedBall 0 1) := fun ν =>
    contDiffOn_closedBall_of_totallyReal_boundary J O hJ f U hU hf hfinj hfimm K hK hKU htr (u ν)
      (hu ν) (hhol ν) (hmaps ν) (hbd ν)
  have hvc : ContinuousOn v (closedBall 0 1) :=
    hlim.continuousOn (Frequently.of_forall fun ν => (hu ν).continuousOn)
  -- a compact target
  obtain ⟨ε, hε, hεO⟩ := (hDc.image_of_continuousOn hvc).exists_cthickening_subset_open hJ.1
    hvO.image_subset
  set K₀ : Set E := cthickening ε (v '' closedBall 0 1) with hK₀
  have hK₀c : IsCompact K₀ := (hDc.image_of_continuousOn hvc).cthickening
  have hK₀ev : ∀ᶠ ν in atTop, Set.MapsTo (u ν) (closedBall 0 1) K₀ := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim ε hε] with ν hν z hz
    exact mem_cthickening_of_dist_le _ (v z) _ _ ⟨z, hz, rfl⟩ (by rw [dist_comm]; exact (hν z hz).le)
  -- uniform bounds, eventually
  choose! r hr hrM using exists_bound_iteratedFDerivWithin_near_totallyReal_boundary J O hJ f U hU hf
    hfinj hfimm K hK hKU htr u v hu hhol hmaps hbd hvc hvO hlim C hC
  obtain ⟨t, hts, htc⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover (fun z => ball z (r z))
    fun z hz => ball_mem_nhds z (hr z hz)
  set K₁ : Set ℂ := closedBall 0 1 \ ⋃ z ∈ t, ball z (r z) with hK₁
  have hK₁c : IsCompact K₁ := hDc.diff (isOpen_biUnion fun z _ => isOpen_ball)
  have hK₁b : K₁ ⊆ ball 0 1 := by
    intro z hz
    by_contra hzb
    refine hz.2 (htc ?_)
    rw [mem_sphere_zero_iff_norm]
    rw [mem_ball_zero_iff, not_lt] at hzb
    exact le_antisymm (mem_closedBall_zero_iff.1 hz.1) hzb
  have hev : ∀ a : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖iteratedFDerivWithin ℝ a (u ν) (closedBall 0 1) z‖ ≤ M := by
    intro a
    obtain ⟨M₁, hM₁⟩ := exists_bound_iteratedFDeriv_of_norm_fderiv_le J O K₀ hJ hK₀c hεO C K₁ hK₁c
      hK₁b a
    choose! M₂ hM₂ using fun z (hz : z ∈ sphere (0 : ℂ) 1) => hrM z hz a
    refine ⟨|M₁| + ∑ z ∈ t, |M₂ z|, ?_⟩
    have hall : ∀ᶠ ν in atTop, ∀ z₀ ∈ t, ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - z₀‖ < r z₀ →
        ‖iteratedFDerivWithin ℝ a (u ν) (closedBall 0 1) z‖ ≤ M₂ z₀ :=
      (Filter.eventually_all_finset t).2 fun z₀ hz₀ => hM₂ z₀ (hts z₀ hz₀)
    filter_upwards [hall, hK₀ev] with ν hν hνK z hz
    by_cases hzt : z ∈ ⋃ z₀ ∈ t, ball z₀ (r z₀)
    · obtain ⟨z₀, hz₀, hzb⟩ := Set.mem_iUnion₂.1 hzt
      refine (hν z₀ hz₀ z hz (by rw [← dist_eq_norm]; exact hzb)).trans ((le_abs_self _).trans ?_)
      exact (Finset.single_le_sum (f := fun z => |M₂ z|) (fun i _ => abs_nonneg _) hz₀).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    · have hzK : z ∈ K₁ := ⟨hz, hzt⟩
      have hzb := hK₁b hzK
      have h1 := hM₁ (u ν) ((hu ν).mono ball_subset_closedBall) (hhol ν)
        (hνK.mono_left ball_subset_closedBall) (hC ν) z hzK
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hDu
        (((hus ν).contDiffAt (closedBall_mem_nhds_of_mem hzb)).of_le (htop a)) hz]
      exact h1.trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)))
  -- uniform bounds for all indices
  have hbound : ∀ a : ℕ, ∃ M : ℝ, ∀ ν, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖iteratedFDerivWithin ℝ a (u ν) (closedBall 0 1) z‖ ≤ M := by
    intro a
    obtain ⟨M, hM⟩ := hev a
    obtain ⟨N, hN⟩ := eventually_atTop.1 hM
    choose B hB using fun ν => hDc.exists_bound_of_continuousOn
      ((hus ν).continuousOn_iteratedFDerivWithin (htop a) hDu)
    refine ⟨|M| + ∑ ν ∈ Finset.range N, |B ν|, fun ν z hz => ?_⟩
    rcases lt_or_ge ν N with h | h
    · refine (hB ν z hz).trans ((le_abs_self _).trans ?_)
      exact (Finset.single_le_sum (f := fun ν => |B ν|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 h)).trans (le_add_of_nonneg_left (abs_nonneg _))
    · exact (hN ν h z hz).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)))
  -- every subsequence has a further subsequence converging to `v`
  have hsub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (u (φ (ψ ν))) (closedBall 0 1))
        (iteratedFDerivWithin ℝ m v (closedBall 0 1)) atTop (closedBall 0 1) := by
    intro φ hφ
    obtain ⟨ψ, hψ, w, hw, hwlim⟩ := exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin
      (convex_closedBall (0 : ℂ) 1) hDi (fun ν => u (φ ν)) (fun ν => hus (φ ν))
      (fun K' hK' _ a => by
        obtain ⟨M, hM⟩ := hbound a
        exact ⟨M, fun ν z hz => hM (φ ν) z (hK' hz)⟩)
    have hwv : Set.EqOn v w (closedBall 0 1) := by
      intro z hz
      have h1 : Tendsto (fun ν => u (φ (ψ ν)) z) atTop (𝓝 (v z)) :=
        (hlim.tendsto_at hz).comp (hφ.comp hψ).tendsto_atTop
      have h2 := (hwlim _ subset_rfl hDc 0).tendsto_at hz
      have h3 := ((continuousMultilinearCurryFin0 ℝ ℂ E).continuous.tendsto _).comp h2
      simp only [Function.comp_def, iteratedFDerivWithin_zero_eq_comp,
        LinearIsometryEquiv.apply_symm_apply] at h3
      exact tendsto_nhds_unique h1 h3
    refine ⟨ψ, hψ, hw.congr hwv, ?_⟩
    exact (hwlim _ subset_rfl hDc m).congr_right fun z hz =>
      (iteratedFDerivWithin_congr hwv hz m).symm
  refine ⟨(hsub id strictMono_id).choose_spec.2.1, ?_⟩
  by_contra hcon
  rw [Metric.tendstoUniformlyOn_iff] at hcon
  push Not at hcon
  obtain ⟨ε', hε', hfr⟩ := hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨ψ, -, -, hψ⟩ := hsub φ hφ
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.1 hψ ε' hε').exists
  obtain ⟨z, hz, hzb⟩ := hbad (ψ j)
  exact absurd (hj z hz) (not_lt.2 hzb)

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hfinj : Set.InjOn f U)
    (hfimm : ∀ y ∈ U, Function.Injective (fderiv ℝ f y))
    (K : Set F) (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ y ∈ K, IsCompl (LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E))
      ((LinearMap.range (fderiv ℝ f y : F →ₗ[ℝ] E)).map (J (f y) : E →ₗ[ℝ] E)))
    (u : ℕ → ℂ → E) (v : ℂ → E) (hu : ∀ ν, ContDiffOn ℝ 1 (u ν) (closedBall 0 1))
    (hhol : ∀ ν, JHolomorphic.IsJHolomorphicOn J (ball 0 1) (u ν))
    (hmaps : ∀ ν, Set.MapsTo (u ν) (closedBall 0 1) O)
    (hbd : ∀ ν, ∀ z ∈ sphere (0 : ℂ) 1, u ν z ∈ f '' K)
    (hvO : Set.MapsTo v (closedBall 0 1) O)
    (hlim : TendstoUniformlyOn u v atTop (closedBall 0 1))
    (C : ℝ) (hC : ∀ ν, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (u ν) z‖ ≤ C) (m : ℕ) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
    TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (u ν) (closedBall 0 1))
      (iteratedFDerivWithin ℝ m v (closedBall 0 1)) atTop (closedBall 0 1) :=
  tendstoUniformlyOn_iteratedFDerivWithin_of_totallyReal_boundary_aux J O hJ f U hU hf hfinj hfimm K hK hKU htr u v hu hhol hmaps hbd hvO hlim C hC m
