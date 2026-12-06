-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceZeroSurvivalMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T23:21:50.608394+00:00
-- url     : https://prove2.me/submissions/863a98a0-c160-43e7-a8c7-f62e9e0f98dc

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_11.hex_25.Thm_Kyprianou_Ch08_StageB_sourceSurvivalScaleFromPositiveDriftV1
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod



open MeasureTheory Filter Set Topology Kyprianou.Ch09.B1 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal
set_option autoImplicit false

/-- Fubini for the exponential of a nonnegative random variable. The
CDF uses the weak inequality, so an atom at zero is retained. -/
private theorem privateExpNegMomentFromCDF {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Ω → ℝ) (hm : Measurable M) (hn : ∀ᵐ w ∂P, 0 ≤ M w) :
    (∫ w, Real.exp (-M w) ∂P) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * P.real {w | M w ≤ t} := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let s := {p : Ω × ℝ | M p.1 ≤ p.2}
  let f := fun p : Ω × ℝ => Real.exp (-p.2)
  let k := s.indicator f
  have hs : MeasurableSet s := measurableSet_le (hm.comp measurable_fst) measurable_snd
  have hF : Integrable f (P.prod μ) := (integrableOn_exp_neg_Ioi 0).comp_snd P
  have hK : Integrable k (P.prod μ) := hF.indicator hs
  have hLeft : ∀ᵐ w ∂P, (∫ t, k (w,t) ∂μ) = Real.exp (-M w) := by
    filter_upwards [hn] with w hw
    have ht : (fun t => k (w,t)) = (Ici (M w)).indicator (fun t => Real.exp (-t)) := by
      funext t
      rfl
    rw [ht, integral_indicator measurableSet_Ici]
    change (∫ t, Real.exp (-t) ∂(volume.restrict (Ioi (0:ℝ))).restrict (Ici (M w))) = _
    rw [Measure.restrict_restrict measurableSet_Ici]
    have he : (Ici (M w) ∩ Ioi (0:ℝ) : Set ℝ) =ᵐ[volume] Ioi (M w) := by
      filter_upwards [(Ioi_ae_eq_Ici (a := M w)).symm] with t ht
      apply propext
      change (t ∈ Ici (M w) ∩ Ioi (0:ℝ)) ↔ t ∈ Ioi (M w)
      change (M w ≤ t) = (M w < t) at ht
      rw [Set.mem_inter_iff]
      change (M w ≤ t ∧ 0 < t) ↔ M w < t
      rw [ht]
      exact ⟨And.left, fun h => ⟨h, hw.trans_lt h⟩⟩
    rw [setIntegral_congr_set he, integral_exp_neg_Ioi]
  have hRight (t : ℝ) :
      (∫ w, k (w,t) ∂P) = Real.exp (-t) * P.real {w | M w ≤ t} := by
    have ht : (fun w => k (w,t)) =
        {w | M w ≤ t}.indicator (fun _ => Real.exp (-t)) := by
      funext w
      rfl
    rw [ht, integral_indicator_const _ (measurableSet_le hm measurable_const)]
    simp [smul_eq_mul,mul_comm]
  rw [← integral_congr_ae hLeft]
  have hswa := integral_integral_swap (f := fun w t => k (w,t)) hK
  simpa only [hRight] using hswa

/-- Weak CDF of the nonnegative depth of the all-time path minimum, with
the same boundary convention (strict ruin) as the source survival law. -/
private theorem privateinfimumSurvivalCDFV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (M : Ω → ℝ) (hM : ∀ᵐ w ∂P, M w = -pathInfAt X ⊤ w)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (hb : ∀ᵐ w ∂P, BddBelow (range (fun s => X s w))) :
    (∀ᵐ w ∂P, 0 ≤ M w) ∧
      ∀ x : ℝ, 0 ≤ x → P.real {w | M w ≤ x} = (P {w | NeverNegative X x w}).toReal := by
  have hRep : ∀ᵐ w ∂P, M w = -sInf (range (fun s => X s w)) := by
    filter_upwards [hM] with w hw
    simpa only [pathInfAt,le_top,Set.ofPred_true,Set.image_univ] using hw
  refine ⟨?_,?_⟩
  · filter_upwards [hRep,h0,hb] with w hr hz hB
    rw [hr,neg_nonneg,← hz]
    exact csInf_le hB ⟨0,rfl⟩
  · intro x hx
    unfold Measure.real
    congr 1
    apply measure_congr
    filter_upwards [hRep,h0,hb] with w hr hz hB
    apply propext
    change M w ≤ x ↔ NeverNegative X x w
    rw [hr,neg_le]
    constructor
    · intro h t ht
      have h' := h.trans (csInf_le hB ⟨t,rfl⟩)
      linarith
    · intro h
      apply le_csInf (Set.range_nonempty (fun s => X s w))
      rintro y ⟨t,rfl⟩
      rcases eq_or_lt_of_le (zero_le (a := t)) with he|he
      · subst t
        change -x ≤ X 0 w
        rw [hz]
        linarith
      · have h' := h t he
        linarith


/-- The zero-scale survival identity immediately gives the undiscounted
McKean moment ratio by integrating the CDF against the exponential density. -/
private theorem privatezeroDiscountMcKeanMomentV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : Ω → ℝ) (hm : Measurable M)
    (h0 : ∀ᵐ w ∂P, 0 ≤ M w) (ψ W : ℝ → ℝ) (m : ℝ)
    (hψ : 0 < ψ 1) (hW : IsScale ψ 0 W)
    (hCDF : ∀ t : ℝ, 0 < t → P.real {w | M w ≤ t} = m * W t) :
    (∫ w, Real.exp (-M w) ∂P) = m / ψ 1 := by
  rw [privateExpNegMomentFromCDF P M hm h0]
  have hLT := (hW.2.2.2 1 zero_le_one (by simpa using hψ)).2
  have he : (∫ t in Ioi (0 : ℝ), Real.exp (-t) * P.real {w | M w ≤ t}) =
      ∫ t in Ioi (0 : ℝ), m * (Real.exp (-t)*W t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change Real.exp (-t) * P.real {w | M w ≤ t} = m * (Real.exp (-t)*W t)
    rw [hCDF t ht]
    ring
  rw [he, integral_const_mul, setIntegral_congr_set (Ioi_ae_eq_Ici (a := (0:ℝ)))]
  simp only [neg_one_mul, sub_zero] at hLT
  rw [hLT, div_eq_mul_inv]


/-- The actual Chapter 8 source survival law gives the full killed-infimum
McKean coefficient at discount zero; finite mean fixes the normalization. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (W : ℝ → ℝ)
    (hExp : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hV : HasSourceScaleFamily ψ V) (hDrift : DriftsToPositiveInfinity P D.X)
    (hW : IsScale ψ 0 W) (hEq : W = V 0) (hψ : 0 < ψ 1)
    (m : ℝ) (hm : HasPositiveFiniteRightPsiSlope ψ m)
    (hI : AEMeasurable (pathInfAt D.X ⊤) P)
    (h0 : ∀ᵐ w ∂P, D.X 0 w = 0)
    (hB : ∀ᵐ w ∂P, BddBelow (range (fun t => D.X t w))) :
    (∫ w, Real.exp (pathInfAt D.X ⊤ w) ∂P) = m / ψ 1 ∧
      (∀ t : ℝ, 0 ≤ t → P.real {w | -pathInfAt D.X ⊤ w ≤ t} = m * W t) := by
  obtain ⟨m', hm', hLaw⟩ := sourceSurvivalScaleFromPositiveDriftV1 Ω P D ψ V hExp hV hDrift
  have he : m' = m := tendsto_nhds_unique hm'.2 hm.2
  subst m'
  let A := hI.mk (pathInfAt D.X ⊤)
  let M := fun w => - A w
  have hM := hI.ae_eq_mk.mono (fun w hw => congrArg Neg.neg hw.symm)
  obtain ⟨hNonneg,hCDF⟩ := privateinfimumSurvivalCDFV1 P D.X M hM h0 hB
  have hMMeas : Measurable M := hI.measurable_mk.neg
  have hI' := privatezeroDiscountMcKeanMomentV1
    P M hMMeas hNonneg ψ W m hψ hW (fun t ht => by rw [hCDF t ht.le,hLaw t ht.le,hEq])
  constructor
  · rw [← hI']
    apply integral_congr_ae
    filter_upwards [hI.ae_eq_mk] with w hw
    change Real.exp (pathInfAt D.X ⊤ w) = Real.exp (-(-A w))
    rw [neg_neg,hw]
  · intro t ht
    have hR : P.real {w | -pathInfAt D.X ⊤ w ≤ t} = P.real {w | M w ≤ t} := by
      unfold Measure.real
      congr 1
      apply measure_congr
      filter_upwards [hM] with w hw
      change (-pathInfAt D.X ⊤ w ≤ t) = (M w ≤ t)
      change M w = -pathInfAt D.X ⊤ w at hw
      rw [hw]
    rw [hR,hCDF t ht,hLaw t ht,hEq]
