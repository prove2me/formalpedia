-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_two_halfDisk_of_isJHolomorphicOn
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T15:12:31.834191+00:00
-- url     : https://prove2.me/submissions/b4ac1dbc-1ed3-4094-8581-bdcf10ce2b26
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_f9.hex_e1.Thm_FiniteEnergyPlane_eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn
import Theorems.hex_ec.hex_77.Thm_FiniteEnergyPlane_contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top
import Theorems.hex_07.hex_2e.Thm_FiniteEnergyPlane_contDiffOn_succ_halfDisk_radius_of_fderivWithin_one
import Theorems.hex_39.hex_ee.Thm_JHolomorphic_contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one
import Theorems.hex_8f.hex_45.Thm_JHolomorphic_isJHolomorphicOn_tangent
import Theorems.hex_86.hex_2c.Thm_JHolomorphic_isAlmostComplexOn_tangent
import Theorems.hex_49.hex_7c.Thm_FiniteEnergyPlane_isCompl_prod_map_tangent
import Theorems.hex_9b.hex_ef.Thm_FiniteEnergyPlane_fderivWithin_halfDisk_one_mem_of_real
import Theorems.hex_e1.hex_c5.Thm_JHolomorphic_memLp_of_continuousOn_compact
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

theorem contDiffOn_two_halfDisk_of_isJHolomorphicOn_glue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E))) :
    ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} := by
  set D : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} with hD
  set D₀ : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} with hD₀
  have hopen : ∀ r : ℝ, IsOpen {z : ℂ | ‖z‖ < r ∧ 0 < z.im} := fun r =>
    (isOpen_lt continuous_norm continuous_const).and
      (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : D₀ ⊆ D := fun z hz => ⟨hz.1, hz.2.le⟩
  have hUD : UniqueDiffOn ℝ D := by
    have hset : D = Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by
      ext z; simp [hD, mem_ball_zero_iff]
    rw [hset]
    refine uniqueDiffOn_convex ((convex_ball _ _).inter ?_) ?_
    · exact convex_halfSpace_ge Complex.imLm.isLinear 0
    · refine ⟨Complex.I / 2, mem_interior_iff_mem_nhds.2 ?_⟩
      have hopen' : IsOpen (Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
      refine Filter.mem_of_superset (hopen'.mem_nhds ⟨?_, ?_⟩)
        (Set.inter_subset_inter_right _ fun z (hz : 0 < z.im) => le_of_lt hz)
      · rw [mem_ball_zero_iff, norm_div, Complex.norm_I]; norm_num
      · show 0 < (Complex.I / 2).im; simp
  -- interior smoothness
  have hsm : ContDiffOn ℝ ∞ u D₀ :=
    JHolomorphic.contDiffOn_of_isJHolomorphicOn_of_contDiffOn_one J O hJ D₀ (hopen 1) u
      (hu.mono hsub) hhol (hmaps.mono_left hsub)
  have hd1 : ContDiffOn ℝ ∞ (fderiv ℝ u) D₀ :=
    hsm.fderiv_of_isOpen (hopen 1) (by simp)
  have hs1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z 1) D₀ := hd1.clm_apply contDiffOn_const
  have hd2c : ContinuousOn (fderiv ℝ (fun z => fderiv ℝ u z 1)) D₀ :=
    hs1.continuousOn_fderiv_of_isOpen (hopen 1) (by simp)
  -- the s-lift and its interior representative
  set v : ℂ → E × E := fun z => (u z, fderivWithin ℝ u D z 1) with hv
  set w : ℂ → E × E := fun z => (u z, fderiv ℝ u z 1) with hw
  have hfwD : ∀ z ∈ D₀, fderivWithin ℝ u D z = fderiv ℝ u z := fun z hz =>
    fderivWithin_of_mem_nhds (Filter.mem_of_superset ((hopen 1).mem_nhds hz) hsub)
  have hvw : ∀ z ∈ D₀, v =ᶠ[𝓝 z] w := by
    intro z hz
    filter_upwards [(hopen 1).mem_nhds hz] with y hy
    simp only [hv, hw, hfwD y hy]
  have hwsm : ContDiffOn ℝ ∞ w D₀ := hsm.prodMk (hd1.clm_apply contDiffOn_const)
  have hvsm : ContDiffOn ℝ ∞ v D₀ := hwsm.congr fun z hz => (hvw z hz).eq_of_nhds
  have hfdc : ContinuousOn (fderivWithin ℝ u D) D := hu.continuousOn_fderivWithin hUD le_rfl
  have hvc : ContinuousOn v D := hu.continuousOn.prodMk (hfdc.clm_apply continuousOn_const)
  -- the lift is holomorphic for the tangent structure
  have hvhol : JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E))) D₀ v := by
    have hH := JHolomorphic.isJHolomorphicOn_tangent J O hJ _ (hopen 1) u
      (hsm.of_le (WithTop.coe_le_coe.2 le_top)) hhol (hmaps.mono_left hsub) 1
    intro z hz
    obtain ⟨hdiff, hdb⟩ := hH z hz
    refine ⟨(hvw z hz).differentiableAt_iff.2 hdiff, ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    rw [(hvw z hz).fderiv_eq]
    simpa only [hv, hfwD z hz] using hdb
  have hvmaps : Set.MapsTo v D (O ×ˢ Set.univ) := fun z hz => ⟨hmaps hz, trivial⟩
  have hvb : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → v z ∈ L.prod L :=
    fun z hz h0 => ⟨hbdry z hz h0, fderivWithin_halfDisk_one_mem_of_real L
      L.closed_of_finiteDimensional u (hu.differentiableOn one_ne_zero) hbdry z hz h0⟩
  have hvL : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 →
      IsCompl (L.prod L) ((L.prod L).map
        ((((J (u z)).comp (ContinuousLinearMap.fst ℝ E E)).prod
          ((J (u z)).comp (ContinuousLinearMap.snd ℝ E E) +
            (fderiv ℝ J (u z) (fderivWithin ℝ u D z 1)).comp
              (ContinuousLinearMap.fst ℝ E E)) : E × E →L[ℝ] E × E) : E × E →ₗ[ℝ] E × E)) :=
    fun z hz h0 => by
      have hinj : Function.Injective (J (u z)) := by
        intro a b hab
        have h2 := hJ.2.2 _ (hmaps ⟨hz, h0.ge⟩)
        have ha := congrArg (fun T : E →L[ℝ] E => T a) h2
        have hb := congrArg (fun T : E →L[ℝ] E => T b) h2
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
          ContinuousLinearMap.id_apply] at ha hb
        rw [hab] at ha
        rw [ha] at hb
        exact neg_inj.1 hb
      exact isCompl_prod_map_tangent (J (u z)) _ hinj L (hL z hz h0)
  -- `L^p` of the first derivative on smaller half-disks
  have hDuLp : ∀ r < 1, MemLp (fderiv ℝ u) (ENNReal.ofReal 3)
      (volume.restrict {z : ℂ | ‖z‖ < r ∧ 0 < z.im}) := by
    intro r hr
    have hK : IsCompact (Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hKD : Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} ⊆ D := fun z hz =>
      ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz.1) hr, hz.2⟩
    have hm := (JHolomorphic.memLp_of_continuousOn_compact (p := ENNReal.ofReal 3) hK
      (hfdc.mono hKD)).mono_measure
        (Measure.restrict_mono (s := {z : ℂ | ‖z‖ < r ∧ 0 < z.im})
          (fun z (hz : ‖z‖ < r ∧ 0 < z.im) => (⟨mem_closedBall_zero_iff.2 hz.1.le, hz.2.le⟩ :
            z ∈ Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im})) le_rfl)
    refine hm.ae_eq ?_
    refine ae_restrict_of_forall_mem (hopen r).measurableSet fun z hz => ?_
    exact hfwD z ⟨lt_trans hz.1 hr, hz.2⟩
  -- the main local statement
  have hmain : ∀ R : ℝ, 0 < R → R < 1 → ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < R ∧ 0 ≤ z.im} := by
    intro R hR0 hR1
    set a : ℝ := (1 - R) / 4 with ha
    have ha0 : 0 < a := by rw [ha]; linarith
    set r₀ : ℝ := R + 3 * a
    set r₁ : ℝ := R + 2 * a
    set r₂ : ℝ := R + a
    have hr₀ : r₀ < 1 := by simp only [r₀, ha]; linarith
    have hD₀r : ∀ r : ℝ, r ≤ 1 → {z : ℂ | ‖z‖ < r ∧ 0 < z.im} ⊆ D₀ := fun r hr z hz =>
      ⟨lt_of_lt_of_le hz.1 hr, hz.2⟩
    have hDr : ∀ r : ℝ, r ≤ 1 → {z : ℂ | ‖z‖ < r ∧ 0 ≤ z.im} ⊆ D := fun r hr z hz =>
      ⟨lt_of_lt_of_le hz.1 hr, hz.2⟩
    -- second derivatives of `u`
    have hW1 := eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn 3 (by norm_num) J O hJ
      L r₀ u (hu.continuousOn.mono (hDr r₀ hr₀.le)) (hsm.mono (hD₀r r₀ hr₀.le))
      (fun z hz => hhol z (hD₀r r₀ hr₀.le hz)) (hmaps.mono_left (hDr r₀ hr₀.le))
      (fun z hz h0 => hbdry z (lt_trans hz hr₀) h0) (fun z hz h0 => hL z (lt_trans hz hr₀) h0)
      (hDuLp r₀ hr₀).2 r₁ (by simp only [r₀, r₁]; linarith)
    -- first derivatives of the lift
    have hr₁ : r₁ ≤ 1 := by simp only [r₁, ha]; linarith
    have hm1 := hDuLp r₁ (by simp only [r₁, ha]; linarith)
    have hm2 : MemLp (fderiv ℝ (fun z => fderiv ℝ u z 1)) (ENNReal.ofReal 3)
        (volume.restrict {z : ℂ | ‖z‖ < r₁ ∧ 0 < z.im}) :=
      ⟨(hd2c.mono (hD₀r r₁ hr₁)).aestronglyMeasurable (hopen r₁).measurableSet, hW1 1⟩
    have hvLp : eLpNorm (fderiv ℝ v) (ENNReal.ofReal 3)
        (volume.restrict {z : ℂ | ‖z‖ < r₁ ∧ 0 < z.im}) < ⊤ := by
      have hg := hm1.norm.add hm2.norm
      have hmeas : AEStronglyMeasurable (fderiv ℝ v)
          (volume.restrict {z : ℂ | ‖z‖ < r₁ ∧ 0 < z.im}) :=
        ((hvsm.continuousOn_fderiv_of_isOpen (hopen 1) (by simp)).mono
          (hD₀r r₁ hr₁)).aestronglyMeasurable (hopen r₁).measurableSet
      refine (hg.of_le hmeas ?_).2
      refine ae_restrict_of_forall_mem (hopen r₁).measurableSet fun z hz => ?_
      have hz1 : z ∈ D₀ := hD₀r r₁ hr₁ hz
      have hdu : DifferentiableAt ℝ u z :=
        (hsm.differentiableOn (by simp)).differentiableAt ((hopen 1).mem_nhds hz1)
      have hdd : DifferentiableAt ℝ (fun z => fderiv ℝ u z 1) z :=
        (hs1.differentiableOn (by simp)).differentiableAt ((hopen 1).mem_nhds hz1)
      rw [(hvw z hz1).fderiv_eq, hw, DifferentiableAt.fderiv_prodMk hdu hdd,
        ContinuousLinearMap.opNorm_prod, Prod.norm_def, Pi.add_apply,
        Real.norm_of_nonneg (by positivity)]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))
    -- second derivatives of the lift
    have hW2 := eLpNorm_fderiv_fderiv_halfDisk_lt_top_of_isJHolomorphicOn 3 (by norm_num) _ _
      (JHolomorphic.isAlmostComplexOn_tangent J O hJ) (L.prod L) r₁ v
      (hvc.mono (hDr r₁ hr₁)) (hvsm.mono (hD₀r r₁ hr₁))
      (fun z hz => hvhol z (hD₀r r₁ hr₁ hz)) (hvmaps.mono_left (hDr r₁ hr₁))
      (fun z hz h0 => hvb z (lt_of_lt_of_le hz hr₁) h0)
      (fun z hz h0 => hvL z (lt_of_lt_of_le hz hr₁) h0) hvLp
    -- `C¹` of the lift up to the axis
    have hr₂ : r₂ ≤ r₁ := by simp only [r₁, r₂]; linarith
    have hH := contDiffOn_one_halfDisk_of_eLpNorm_fderiv_fderiv_lt_top 3 (by norm_num) r₂ v
      (hvc.mono (hDr r₂ (hr₂.trans hr₁)))
      ((hvsm.mono (hD₀r r₂ (hr₂.trans hr₁))).of_le (WithTop.coe_le_coe.2 le_top))
      (lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono
        (fun (z : ℂ) (hz : ‖z‖ < r₂ ∧ 0 < z.im) => (⟨lt_of_lt_of_le hz.1 hr₂, hz.2⟩ :
          ‖z‖ < r₁ ∧ 0 < z.im)) le_rfl)) hvLp)
      (hW2 r₂ (by simp only [r₁, r₂]; linarith)) R (by simp only [r₂]; linarith)
    -- the `s`-derivative within the smaller half-disk
    have hset : {z : ℂ | ‖z‖ < R ∧ 0 ≤ z.im} = D ∩ Metric.ball (0 : ℂ) R := by
      ext z
      simp only [hD, Set.mem_setOf_eq, Set.mem_inter_iff, mem_ball_zero_iff]
      exact ⟨fun h => ⟨⟨lt_trans h.1 hR1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    have hds : ContDiffOn ℝ (1 : ℕ)
        (fun z => fderivWithin ℝ u {z : ℂ | ‖z‖ < R ∧ 0 ≤ z.im} z 1)
        {z : ℂ | ‖z‖ < R ∧ 0 ≤ z.im} := by
      refine (contDiff_snd.comp_contDiffOn hH).congr fun z hz => ?_
      simp only [Function.comp_apply, hv]
      rw [hset, fderivWithin_inter (Metric.isOpen_ball.mem_nhds
        (by rw [hset] at hz; exact hz.2))]
    have hrec := contDiffOn_succ_halfDisk_radius_of_fderivWithin_one J O hJ R hR0 u 1
      (hu.mono (hDr R hR1.le)) (fun z hz => hhol z (hD₀r R hR1.le hz))
      (hmaps.mono_left (hDr R hR1.le)) (by exact_mod_cast hu.mono (hDr R hR1.le)) hds
    exact_mod_cast hrec
  -- patch the local statements
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  have hz1 : ‖z‖ < 1 := hz.1
  refine ⟨Metric.ball 0 ((‖z‖ + 1) / 2), Metric.isOpen_ball,
    mem_ball_zero_iff.2 (by linarith), ?_⟩
  have h := hmain ((‖z‖ + 1) / 2) (by positivity) (by linarith)
  refine h.congr_mono ?_ ?_
  · intro y _; rfl
  · intro y hy
    exact ⟨mem_ball_zero_iff.1 hy.2, hy.1.2⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (L : Submodule ℝ E) (u : ℂ → E)
    (hu : ContDiffOn ℝ 1 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hhol : JHolomorphic.IsJHolomorphicOn J {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} u)
    (hmaps : Set.MapsTo u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} O)
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L)
    (hL : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → IsCompl L (L.map (J (u z) : E →ₗ[ℝ] E))) :
    ContDiffOn ℝ 2 u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} :=
  contDiffOn_two_halfDisk_of_isJHolomorphicOn_glue J O hJ L u hu hhol hmaps hbdry hL
