-- Prove2me | solution 1 for Mata2024.Bridges.drawdownPotentialRightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:30:53.204099+00:00
-- url     : https://prove2.me/submissions/2a6f8f4d-d5aa-4948-8bbe-2ff9f66feb6e

import Theorems.hex_6f.hex_b4.Thm_Noba2021_Bridges_strictPassageRightLevelContinuous
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_b6.hex_1a.Thm_Noba2021_Bridges_drawdownRegularVersion
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

-- PROVE2ME TARGET PREAMBLE END
private theorem drawdownOccupationData {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ D : ℝ≥0 → Ω → ℝ,
      Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞))) ∧
      (∀ ω T, ∃ B, ∀ t ≤ T, D t ω ≤ B) ∧
      ∀ᵐ ω ∂P, ∀ a ≥ 0, (∀ t, upper M a a t ω = a-D t ω) ∧
        strictBelow (upper M a a) 0 ω = Noba2021.firstAbove D a ω := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨D,hM,hC,hB,hEq⟩ := Noba2021.Bridges.drawdownRegularVersion N
  obtain ⟨Ev,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hQ : Measurable (fun ω => fun t => D t ω) := measurable_pi_lambda _ hM
  have hDJ : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) := by
    have H := hEm.comp ((hQ.comp measurable_fst).prodMk measurable_snd.real_toNNReal)
    convert H using 1
    funext p
    exact (hE (fun t => D t p.1) (hC p.1) p.2.toNNReal).symm
  refine ⟨D,hDJ,fun a => Noba2021.Bridges.strictPositivePassageMeasurable D a hM hC,hB,?_⟩
  filter_upwards [hEq] with ω ho
  intro a ha
  have hU (t : ℝ≥0) : upper M a a t ω = a-D t ω := by
    simp [upper,ho t,N]
  have hZ : upper M a a 0 ω = a := by
    simp [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,congrFun M.levy.start_zero ω]
  refine ⟨hU,?_⟩
  unfold strictBelow Noba2021.firstAbove
  congr 1
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht0 : 0 < t := by
      by_contra hn
      have hh : t = 0 := le_antisymm (le_of_not_gt hn) bot_le
      rw [hh,hZ] at ht
      exact ht.not_ge ha
    rw [hU] at ht
    exact ⟨t,ht0,sub_neg.mp ht,rfl⟩
  · rintro ⟨t,ht0,ht,rfl⟩
    exact ⟨t,by rw [hU]; exact sub_neg.mpr ht,rfl⟩

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (θ C : ℝ) (hθ : 0 < θ) (f : ℝ → ℝ) (hf : Measurable f)
    (hF : ∀ x, 0 ≤ f x ∧ f x ≤ C) (hRight : ∀ x, ContinuousWithinAt f (Ici x) x) :
    ∀ a ≥ 0, ContinuousWithinAt (fun b => Hres M θ b f b) (Ioi a) a := by
  obtain ⟨D,hDJ,hTm,hLocal,hData⟩ := drawdownOccupationData M
  let T (a : ℝ) (ω : Ω) := Noba2021.firstAbove D a ω
  let μ := volume.restrict (Ici (0:ℝ))
  let G (a : ℝ) (p : Ω×ℝ) :=
    if (p.2.toNNReal : WithTop ℝ≥0) < T a p.1 then Real.exp (-θ*p.2)*f (a-D p.2.toNNReal p.1) else 0
  have hG (a : ℝ) : Measurable (G a) := by
    have hTj : Measurable (fun p : Ω×ℝ => (T a p.1 : ℝ≥0∞)) := (hTm a).comp measurable_fst
    have hτ : Measurable (fun p : Ω×ℝ => (p.2.toNNReal : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
    have hlt : MeasurableSet {p : Ω×ℝ | (p.2.toNNReal : ℝ≥0∞) < (T a p.1 : ℝ≥0∞)} :=
      measurableSet_lt hτ hTj
    exact Measurable.ite hlt
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)).mul
          (hf.comp (measurable_const.sub hDJ))) measurable_const
  have hBound (a : ℝ) (p : Ω×ℝ) : ‖G a p‖ ≤ Real.exp (-θ*p.2)*C := by
    rw [Real.norm_eq_abs]
    unfold G
    split_ifs
    · rw [abs_mul,abs_of_nonneg (Real.exp_nonneg _),abs_of_nonneg (hF _).1]
      exact mul_le_mul_of_nonneg_left (hF _).2 (Real.exp_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (Real.exp_nonneg _) ((hF 0).1.trans (hF 0).2)
  have he : Integrable (fun t : ℝ => Real.exp (-θ*t)) μ :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_exp_mul_Ioi (neg_neg_of_pos hθ) 0)
  have hBoundI : Integrable (fun p : Ω×ℝ => Real.exp (-θ*p.2)*C) (P.prod μ) :=
    (he.mul_const C).comp_snd P
  have hGi (a : ℝ) : Integrable (G a) (P.prod μ) :=
    hBoundI.mono' (hG a).aestronglyMeasurable (ae_of_all _ (hBound a))
  have hEq (a : ℝ) (ha : 0 ≤ a) : Hres M θ a f a = ∫ p, G a p ∂(P.prod μ) := by
    rw [integral_prod _ (hGi a)]
    unfold Hres occupation
    apply integral_congr_ae
    filter_upwards [hData] with ω ho
    obtain ⟨hU,hT⟩ := ho a ha
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    simp only [G, hU, hT, T]
  intro a ha
  have hTa (ω : Ω) : Tendsto (fun b => (T b ω : ℝ≥0∞)) (𝓝[>] a) (𝓝 (T a ω : ℝ≥0∞)) := by
    have H := Noba2021.Bridges.strictPassageRightLevelContinuous (fun t => D t ω) a
    exact H
  have hNE : ∀ᵐ p ∂(P.prod μ), (p.2.toNNReal : ℝ≥0∞) ≠ T a p.1 := by
    have hTj : Measurable (fun p : Ω×ℝ => (T a p.1 : ℝ≥0∞)) := (hTm a).comp measurable_fst
    have hτ : Measurable (fun p : Ω×ℝ => (p.2.toNNReal : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun hτ hTj).compl)).mpr
    apply Eventually.of_forall
    intro ω
    cases hω : T a ω with
    | top =>
      exact Eventually.of_forall (fun t he => by
        change (t.toNNReal : WithTop ℝ≥0) = T a ω at he
        rw [hω] at he
        exact WithTop.coe_ne_top he)
    | coe s =>
      have hn : ∀ᵐ t : ℝ ∂μ, t ≠ (s:ℝ) := by
        have hn0 : μ ({(s:ℝ)} : Set ℝ) = 0 := measure_singleton _
        exact (measure_eq_zero_iff_ae_notMem.mp hn0).mono (fun t ht => fun he => ht (Set.mem_singleton_iff.mpr he))
      filter_upwards [hn,ae_restrict_mem measurableSet_Ici] with t ht ht0
      intro he
      change (t.toNNReal : WithTop ℝ≥0) = T a ω at he
      rw [hω] at he
      have h := WithTop.coe_injective he
      exact ht (by simpa only [Real.coe_toNNReal _ ht0] using congrArg (fun z : ℝ≥0 => (z:ℝ)) h)
  have hc : ∀ᵐ p ∂(P.prod μ), Tendsto (fun b => G b p) (𝓝[>] a) (𝓝 (G a p)) := by
    filter_upwards [hNE] with p hp
    rcases lt_or_gt_of_ne hp with hp | hp
    · have hEventually := (hTa p.1).eventually (Ioi_mem_nhds hp)
      rw [show G a p = Real.exp (-θ*p.2)*f (a-D p.2.toNNReal p.1) from if_pos hp]
      have hshift : Tendsto (fun b : ℝ => b-D p.2.toNNReal p.1) (𝓝[>] a)
          (𝓝[≥] (a-D p.2.toNNReal p.1)) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · exact (show Tendsto (fun b : ℝ => b) (𝓝[>] a) (𝓝 a) from nhdsWithin_le_nhds).sub_const _
        · filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a)] with b hb
          exact sub_le_sub_right (mem_Ioi.mp hb).le _
      have hcont : Tendsto (fun b : ℝ => Real.exp (-θ*p.2)*f (b-D p.2.toNNReal p.1))
          (𝓝[>] a) (𝓝 (Real.exp (-θ*p.2)*f (a-D p.2.toNNReal p.1))) :=
        tendsto_const_nhds.mul ((show Tendsto f (𝓝[≥] (a-D p.2.toNNReal p.1)) (𝓝 (f (a-D p.2.toNNReal p.1))) from hRight _).comp hshift)
      refine hcont.congr' ?_
      filter_upwards [hEventually] with b hb
      exact (if_pos hb).symm
    · have hEventually := (hTa p.1).eventually (Iio_mem_nhds hp)
      rw [show G a p = 0 from if_neg hp.not_gt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hEventually] with b hb
      exact (if_neg (mem_Iio.mp hb).not_gt).symm
  have hVm := tendsto_integral_filter_of_dominated_convergence (fun p : Ω×ℝ => Real.exp (-θ*p.2)*C)
    (Eventually.of_forall (fun a => (hG a).aestronglyMeasurable))
    (Eventually.of_forall (fun a => ae_of_all _ (hBound a))) hBoundI hc
  change Tendsto (fun b => Hres M θ b f b) (𝓝[>] a) (𝓝 (Hres M θ a f a))
  rw [hEq a ha]
  refine hVm.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a)] with b hb
  exact (hEq b (ha.trans hb.le)).symm
