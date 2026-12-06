-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_part_exercise_9_2_ii
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:43:54.924503+00:00
-- url     : https://prove2.me/submissions/d574c1ee-a9a9-47ee-b172-5d2e87859fad

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_35.hex_f6.Thm_Kyprianou_Ch09_B1_sourceBVExponentSlopeAtInfinityV2
import Theorems.hex_30.hex_e3.Thm_Kyprianou_Ch09_B1_sourceNotAntitoneOfPositiveExponentSlopeV1
import Theorems.hex_9a.hex_8f.Thm_Kyprianou_Ch09_bvSourceModelToChapterEightV1
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_23.hex_40.Thm_Kyprianou_Ch08_StageB_source_result81_law_laplace_convex
import Theorems.hex_79.hex_5c.Thm_Kyprianou_Ch09_convexPositiveDiscountTransformThresholdV1
import Theorems.hex_f9.hex_d9.Thm_Kyprianou_Ch09_B1_sourceRussianTiltFromChapterEightV1
import Theorems.hex_76.hex_a6.Thm_Kyprianou_Ch09_B1_sourceScaleOriginFromAsymptoticSlopeV1
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Theorems.hex_50.hex_f2.Thm_Kyprianou_Ch09_B1_sourceRussianThresholdRootV1
import Theorems.hex_4c.hex_69.Thm_Kyprianou_Ch09_B1_sourceRussianGapFromTiltV1
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Theorems.hex_fe.hex_eb.Thm_Kyprianou_Ch09_B1_sourceRussianCandidateKinkV1
import Theorems.hex_33.hex_38.Thm_Kyprianou_Ch09_B1_sourceRussianCandidateConvexV1
import Theorems.hex_46.hex_06.Thm_Kyprianou_Ch09_Games_russianGamePenaltyThresholdUniqueV1
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09 Kyprianou.Ch09.B1

private theorem exerciseGameScaleInputs {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (q : ℝ) (W : ℝ → ℝ) (hX : SourceModel P X F)
    (hBV : IsBVNegativeLevy P X ψ d S J) (hq : ψ 1 < q) (hq0 : 0 < q)
    (hqd : q < d) (hW : IsScale ψ q W) :
    ∃ D : SpectrallyNegativeModel Ω P, D.X = X ∧
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ ∧
    ∃ V : ℝ → ℝ → ℝ, HasSourceScaleFamily ψ V ∧ IsScaleTransformDomainBridge ψ q ∧
      1 < Phi ψ q ∧ MonotoneOn W (Ici 0) ∧
      MonotoneOn (fun u => Real.exp (-Phi ψ q*u)*W u) (Ici 0) ∧
      W 0 = 1/d ∧ 0 < russianThreshold q W ∧
      scaleZ q W (russianThreshold q W) = q * W (russianThreshold q W) := by
  have hBVψ := hBV.2.2.2.2.2
  have hSlope := sourceBVExponentSlopeAtInfinityV2 J ψ d hBVψ
  have hNA := sourceNotAntitoneOfPositiveExponentSlopeV1
    P X ψ d hX.1.start_zero hBV.2.2.1 hBV.1 hSlope
  obtain ⟨D, hDX, _, hDψ⟩ := bvSourceModelToChapterEightV1 P F X ψ d S J hX hBV hNA
  obtain ⟨V, hV, _⟩ := source_result81_scale_exists_positive Ω P D ψ hDψ
  have hConv := source_result81_law_laplace_convex Ω P D ψ hDψ
  have hzero : ψ 0 = 0 := by rw [hBVψ 0 le_rfl]; simp
  have hRoot := (hV q hq0.le).1
  have hDom : IsScaleTransformDomainBridge ψ q :=
    ⟨hRoot, convexPositiveDiscountTransformThresholdV1 ψ q (Phi ψ q)
      hConv hzero hq0 hRoot.2.1.1 hRoot.2.1.2⟩
  obtain ⟨hφ,hMon,hTilt⟩ := sourceRussianTiltFromChapterEightV1 P D ψ q W V hDψ hW hV hDom hq
  have hW0 := sourceScaleOriginFromAsymptoticSlopeV1 ψ q d W hBV.1 hW hMon hSlope
  have hW0p : 0 < W 0 := by rw [hW0]; exact one_div_pos.mpr hBV.1
  have hZc := (sourceRussianScaleZBasicV1 q W hq0.le hW.2.2.1 hW.2.1).1
  have hCross := (sourceRussianGapFromTiltV1 q (Phi ψ q) W
    hq0 hφ hW0p hW.2.1 hW.2.2.1 hTilt).2
  have hCont : ContinuousOn (fun u => scaleZ q W u - q * W u) (Ici 0) :=
    hZc.continuousOn.sub (continuousOn_const.mul hW.2.2.1)
  have hGap0 : q * W 0 < 1 := by rw [hW0, mul_one_div, div_lt_iff₀ hBV.1, one_mul]; exact hqd
  obtain ⟨ha, ha0⟩ := sourceRussianThresholdRootV1 q W hCont hGap0 hCross
  exact ⟨D,hDX,hDψ,V,hV,hDom,hφ,hMon,hTilt,hW0,ha,ha0⟩

private theorem exerciseGameOriginSlope (q z : ℝ) (W : ℝ → ℝ)
    (hz : 0 < z) (hzT : z < russianThreshold q W) (hW : ContinuousOn W (Ici 0)) :
    let v := fun x : ℝ => Real.exp x * scaleZ q W (z-x)
    DifferentiableWithinAt ℝ v (Ici 0) 0 ∧
      derivWithin v (Ici 0) 0 = scaleZ q W z - q*W z ∧
      0 < derivWithin v (Ici 0) 0 := by
  intro v
  have hGap : q*W z < scaleZ q W z := by
    apply lt_of_not_ge
    intro h
    have hm : z ∈ {y : ℝ | 0 ≤ y ∧ scaleZ q W y ≤ q*W y} := ⟨hz.le,h⟩
    have hB : BddBelow {y : ℝ | 0 ≤ y ∧ scaleZ q W y ≤ q*W y} :=
      ⟨0, fun _ hw => hw.1⟩
    exact (not_le_of_gt hzT) (csInf_le hB hm)
  let Wc := fun y => W (max y 0)
  have hc : Continuous Wc :=
    hW.comp_continuous (continuous_id.max continuous_const) (fun y => le_max_right y 0)
  have hp : HasDerivAt (fun x => ∫ y in (0:ℝ)..x, Wc y) (W z) z := by
    have h := intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 z) (hc.stronglyMeasurableAtFilter volume (𝓝 z)) hc.continuousAt
    simpa only [Wc,max_eq_left hz.le] using h
  have hArg : HasDerivAt (fun y : ℝ => z-y) (-1) 0 := by
    simpa only [id_eq] using (hasDerivAt_id (0:ℝ)).const_sub z
  have hZ : HasDerivAt (fun y => scaleZ q W (z-y)) (-(q*W z)) 0 := by
    have hp' : HasDerivAt (fun x => ∫ y in (0:ℝ)..x, Wc y) (W z)
        ((fun y : ℝ => z-y) 0) := by simpa only [sub_zero] using hp
    have h := ((hp'.comp 0 hArg).const_mul q).add_const 1
    have he : (fun y => scaleZ q W (z-y)) =ᶠ[𝓝 (0:ℝ)]
        (fun y => q*(∫ s in (0:ℝ)..(z-y), Wc s)+1) := by
      filter_upwards [Iio_mem_nhds hz] with y hy
      have hn : 0 ≤ z-y := sub_nonneg.mpr hy.le
      have hi : (∫ s in (0:ℝ)..(z-y), W s) = (∫ s in (0:ℝ)..(z-y), Wc s) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hn]
        intro s hs
        simp only [Wc,max_eq_left hs.1]
      simp only [scaleZ,max_eq_left hn,hi,add_comm]
    have hl : HasDerivAt (fun y => q*(∫ s in (0:ℝ)..(z-y), Wc s)+1)
        (-(q*W z)) 0 := by
      simpa only [Function.comp_def,mul_neg_one,mul_neg,mul_one,one_mul] using h
    exact hl.congr_of_eventuallyEq he
  have hv : HasDerivAt v (scaleZ q W z - q*W z) 0 := by
    have h := (Real.hasDerivAt_exp 0).fun_mul hZ
    simpa [v,sub_eq_add_neg,add_comm] using h
  have huv : UniqueDiffWithinAt ℝ (Ici (0:ℝ)) 0 := uniqueDiffWithinAt_Ici _
  have hd : HasDerivWithinAt v (scaleZ q W z-q*W z) (Ici 0) 0 := hv.hasDerivWithinAt
  exact ⟨hd.differentiableWithinAt, hd.derivWithin huv, by
    rw [hd.derivWithin huv]
    exact sub_pos.mpr hGap⟩

private theorem exerciseGameLowAnalytic (ψ : ℝ → ℝ) (q d θ δ : ℝ) (W : ℝ → ℝ)
    (hq : 0 < q) (hd : 0 < d) (hθ : 1 < θ) (hδ : 0 < δ)
    (hW : IsScale ψ q W) (hW0 : W 0 = 1/d)
    (hMon : MonotoneOn W (Ici 0))
    (hTilt : MonotoneOn (fun u => Real.exp (-θ*u)*W u) (Ici 0))
    (ha : 0 < russianThreshold q W)
    (hδsmall : 1 + δ < scaleZ q W (russianThreshold q W)) :
    (∃! z : ℝ, 0 < z ∧ z < russianThreshold q W ∧ scaleZ q W z = 1 + δ) ∧
    (∀ z : ℝ, 0 < z → z < russianThreshold q W →
      scaleZ q W z = 1 + δ →
      let v := fun x : ℝ => Real.exp x * scaleZ q W (z - x)
      ConvexOn ℝ (Ici 0) v ∧ ContinuousAt v z ∧
        DifferentiableWithinAt ℝ v (Ici 0) 0 ∧
        0 < derivWithin v (Ici 0) 0 ∧
        DifferentiableWithinAt ℝ v (Iic z) z ∧
        derivWithin v (Iic z) z = Real.exp z * (1 - q / d)) := by
  have hW0p : 0 < W 0 := by rw [hW0]; exact one_div_pos.mpr hd
  obtain ⟨hZc,hZ0,_⟩ := sourceRussianScaleZBasicV1 q W hq.le hW.2.2.1 hW.2.1
  have hAnti := (sourceRussianGapFromTiltV1 q θ W hq hθ hW0p hW.2.1 hW.2.2.1 hTilt).1
  have hWpos : ∀ u ∈ Icc 0 (russianThreshold q W), 0 < W u :=
    fun u hu => hW0p.trans_le (hMon (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.mpr (le_refl 0)) (show u ∈ Ici 0 from hu.1) hu.1)
  refine ⟨Kyprianou.Ch09.Games.russianGamePenaltyThresholdUniqueV1 ψ W q
    (russianThreshold q W) δ hq ha hδ hW hWpos hδsmall, ?_⟩
  intro z hz hza _ v
  obtain ⟨hD0,hD0eq,hD0p⟩ := exerciseGameOriginSlope q z W hz hza hW.2.2.1
  obtain ⟨hFit,hLeft,_,hKink,_⟩ := sourceRussianCandidateKinkV1 q d z W hq hd
    hW.1 hW.2.2.1 hW0
  have hConv := sourceRussianCandidateConvexV1 q z W hq.le hz hW.2.2.1 hW0p.le hZc
    (hAnti.mono (fun _ hu => hu.1)) (by linarith : q * W z ≤ scaleZ q W z)
  have hRight : HasDerivWithinAt v (Real.exp z) (Ici z) z := by
    apply (Real.hasDerivAt_exp z).hasDerivWithinAt.congr_of_mem _ le_rfl
    intro u hu
    change Real.exp u * scaleZ q W (z-u) = Real.exp u
    rw [hZ0 _ (sub_nonpos.mpr hu), mul_one]
  refine ⟨hConv,hFit,hD0,hD0p,hLeft,?_⟩
  rw [hKink, hRight.derivWithin (uniqueDiffWithinAt_Ici _)]
  ring

theorem solution :
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (q δ : ℝ) (W : ℝ → ℝ)
    (hX : B1.SourceModel P X F)
    (hBV : B1.IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hψ : 0 < ψ 1) (hq : ψ 1 < q) (hqd : q < d)
    (hδ : 0 < δ) (hScale : B1.IsScale ψ q W),
    1 + δ < B1.scaleZ q W (B1.russianThreshold q W) →
    (∃! z : ℝ, 0 < z ∧ z < B1.russianThreshold q W ∧
      B1.scaleZ q W z = 1 + δ) ∧
    (∀ z : ℝ, 0 < z → z < B1.russianThreshold q W →
      B1.scaleZ q W z = 1 + δ →
      let v := fun x : ℝ => Real.exp x * B1.scaleZ q W (z - x)
      ConvexOn ℝ (Set.Ici 0) v ∧ ContinuousAt v z ∧
        DifferentiableWithinAt ℝ v (Set.Ici 0) 0 ∧
        0 < derivWithin v (Set.Ici 0) 0 ∧
        DifferentiableWithinAt ℝ v (Set.Iic z) z ∧
        derivWithin v (Set.Iic z) z = Real.exp z * (1 - q / d)) := by
  intro Ω m P pp F X ψ d S J q δ W hX hBV hψ hq hqd hδ hW hl
  have hq0 := hψ.trans hq
  obtain ⟨D,hDX,hDψ,V,hV,hDom,hφ,hMon,hTilt,hW0,ha,ha0⟩ :=
    exerciseGameScaleInputs P F X ψ d S J q W hX hBV hq hq0 hqd hW
  exact exerciseGameLowAnalytic ψ q d (Phi ψ q) δ W
    hq0 hBV.1 hφ hδ hW hW0 hMon hTilt ha hl
