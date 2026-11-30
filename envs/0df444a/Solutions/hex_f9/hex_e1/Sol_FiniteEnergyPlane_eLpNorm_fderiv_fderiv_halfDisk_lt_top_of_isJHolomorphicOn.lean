-- Prove2me | solution 1 for FiniteEnergyPlane.eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T15:29:11.707018+00:00
-- url     : https://prove2.me/submissions/bcd34dc7-0323-43e4-9b52-d43462befe3a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_b7.hex_43.Thm_FiniteEnergyPlane_exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

theorem eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn_glue {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, ∀ e : ℂ, eLpNorm (fderiv ℝ (fun z => fderiv ℝ u z e)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) < ⊤ := by
  intro r hr e
  set q : ℝ≥0∞ := ENNReal.ofReal p with hq
  have hq0 : q ≠ 0 := by rw [hq]; simp; linarith
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set g : ℂ → ℂ →L[ℝ] E := fderiv ℝ (fun z => fderiv ℝ u z e) with hg
  set H : Set ℂ := {z : ℂ | 0 < z.im} with hH
  set D₀ : Set ℂ := {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} with hD₀
  have hD₀o : IsOpen D₀ :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  -- `g` is continuous on the open half-disk
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) D₀ :=
    hs.fderiv_of_isOpen hD₀o (WithTop.coe_le_coe.2 le_top)
  have h2 : ContDiffOn ℝ 1 (fun z => fderiv ℝ u z e) D₀ := h1.clm_apply contDiffOn_const
  have hgc : ContinuousOn g D₀ := h2.continuousOn_fderiv_of_isOpen hD₀o le_rfl
  let P : Set ℂ → Prop := fun s => eLpNorm g q (volume.restrict (s ∩ H)) < ⊤
  have hiff : ∀ s, P s ↔ ∫⁻ z in s ∩ H, ‖g z‖ₑ ^ q.toReal < ⊤ := fun s =>
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0 hqt
  set S : Set ℂ := closedBall 0 r ∩ {z : ℂ | 0 ≤ z.im} with hS
  have hSc : IsCompact S :=
    (isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hPS : P S := by
    refine hSc.induction_on (p := P) ?_ ?_ ?_ ?_
    · simp [P]
    · intro s t hst ht
      exact lt_of_le_of_lt
        (eLpNorm_mono_measure _ (Measure.restrict_mono (inter_subset_inter_left _ hst) le_rfl)) ht
    · intro s t hs' ht'
      rw [hiff] at hs' ht' ⊢
      rw [union_inter_distrib_right]
      exact lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.2 ⟨hs', ht'⟩)
    · intro z hz
      have hzr : ‖z‖ ≤ r := by simpa using hz.1
      rcases (show (0 : ℝ) ≤ z.im from hz.2).eq_or_lt with h0 | hpos
      · -- a boundary point
        have hx : |z.re| < ρ := lt_of_le_of_lt (Complex.abs_re_le_norm z) (by linarith)
        obtain ⟨δ, hδ, hK⟩ := exists_eLpNorm_fderiv_fderiv_halfBall_lt_top_of_isJHolomorphicOn p hp
          J O hJ L ρ u hc hs hhol hmaps hbdry hL hLp e z.re hx
        have hzre : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
        rw [hzre] at hK
        exact ⟨ball z δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), hK⟩
      · -- an interior point
        have hzD : z ∈ D₀ := ⟨by linarith, hpos⟩
        obtain ⟨ε, hε, hεD⟩ := nhds_basis_closedBall.mem_iff.1 (hD₀o.mem_nhds hzD)
        obtain ⟨C, hC⟩ := (isCompact_closedBall z ε).exists_bound_of_continuousOn (hgc.mono hεD)
        refine ⟨ball z ε, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hε), ?_⟩
        have hmeas : MeasurableSet (ball z ε ∩ H) :=
          measurableSet_ball.inter (measurableSet_lt measurable_const Complex.measurable_im)
        have hbd : ∀ᵐ x ∂(volume.restrict (ball z ε ∩ H)), ‖g x‖ ≤ C :=
          ae_restrict_of_forall_mem hmeas fun x hx => hC x (ball_subset_closedBall hx.1)
        refine lt_of_le_of_lt (eLpNorm_le_of_ae_bound hbd) (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
        rw [Measure.restrict_apply_univ]
        refine ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) ?_
        exact (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
  refine lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)) hPS
  intro z hz
  exact ⟨⟨by simpa using hz.1.le, hz.2.le⟩, hz.2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory
open scoped ContDiff ENNReal

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p)
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (L : Submodule ℝ E) (ρ : ℝ) (u : ℂ → E)
    (hc : ContinuousOn u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im})
    (hs : ContDiffOn ℝ ∞ u {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < ρ ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < ρ → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E)))
    (hLp : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < ρ ∧ 0 < z.im}) < ⊤) :
    ∀ r < ρ, ∀ e : ℂ, eLpNorm (fderiv ℝ (fun z => fderiv ℝ u z e)) (ENNReal.ofReal p)
      (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) < ⊤ :=
  eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn_glue p hp J O hJ L ρ u hc hs hhol hmaps hbdry hL hLp
