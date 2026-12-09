-- Prove2me | solution 1 for Noba2021.Bridges.classicalCoreMarkedKilledIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T22:07:44.539998+00:00
-- url     : https://prove2.me/submissions/97d3aada-6845-4548-b0ad-379bd6d48c17

import Theorems.hex_99.hex_a8.Thm_Noba2021_Bridges_classicalKilledOccupancyTestReal
import Theorems.hex_20.hex_23.Thm_Noba2021_Bridges_classicalCoreKilledClockAndPathMeasurable
import Theorems.hex_ed.hex_e5.Thm_Noba2021_Bridges_measurableIntegralCompletion
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ≥0 → ℝ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
    (N : SpectrallyNegativeLevy P.completion F) [IsProbabilityMeasure P.completion]
    (hN : ∀ᵐ w ∂P.completion, ∀ t,N.X t w=Y w t)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a q x : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hc : Continuous W)
    (Q : Measure ℝ) (hQ : IsIntervalKilledResolvent P.completion (shifted N.X x) q a Q)
    (hDen : Q=(volume.restrict (Icc 0 a)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W a x y)))
    (hK : ∀ y∈Ioo 0 a,0 ≤ killedIntervalDensity W a x y)
    (U D : Ω → WithTop ℝ≥0)
    (hUD : ∀ᵐ w ∂P, U w=firstAbove (fun t (_ : Unit) => x+Y w t) a () ∧
      D w=firstBelow (fun t (_ : Unit) => x+Y w t) 0 ())
    (E : (ℝ≥0 → ℝ)×ℝ≥0 → ℝ) (hEm : Measurable E)
    (hE : ∀ y : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt y (Ici t) t) → ∀ t,E (y,t)=y t)
    (hYm : Measurable Y) (hU : Measurable U) (hD : Measurable D)
    (p : ℝ → ℝ) (hp : Measurable p) (hb : ∀ y,p y∈Icc (0:ℝ) 1) :
    let S (w : Ω) : Set ℝ := {t | (t.toNNReal:WithTop ℝ≥0) < min (U w) (D w)}
    (∫ w, ∫ t in Ici (0:ℝ)∩S w,
      Real.exp (-q*t)*(∫ z,p (x+E (Y w,t.toNNReal)+z) ∂μ) ∂volume ∂P) =
    ∫ y in Ioo (0:ℝ) a,killedIntervalDensity W a x y*(∫ z,p (y+z) ∂μ) ∂volume := by
  let S (w : Ω) : Set ℝ := {t | (t.toNNReal:WithTop ℝ≥0) < min (U w) (D w)}
  let H (y : ℝ) : ℝ := ∫ z,p (y+z) ∂μ
  have hm : Measurable (fun z : ℝ×ℝ => p (z.1+z.2)) := hp.comp (measurable_fst.add measurable_snd)
  have hH : Measurable H := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hB (y : ℝ) : H y∈Icc (0:ℝ) 1 := by
    refine ⟨integral_nonneg (fun z => (hb (y+z)).1),?_⟩
    have hI : Integrable (fun z => p (y+z)) μ :=
      Integrable.of_bound (hp.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
        (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hb (y+z)).1]; exact (hb (y+z)).2))
    have hh := integral_mono hI (integrable_const 1) (fun z => (hb (y+z)).2)
    simpa only [integral_const,probReal_univ,one_smul] using hh
  let g (w : Ω×ℝ) := if (w.2.toNNReal:WithTop ℝ≥0) < min (U w.1) (D w.1) then
    Real.exp (-q*w.2)*H (x+E (Y w.1,w.2.toNNReal)) else 0
  have hId : Measurable (fun z : WithTop ℝ≥0 => (z:ℝ≥0∞)) := by
    have hc : Continuous (fun z : WithTop ℝ≥0 => (z:ℝ≥0∞)) := continuous_id
    exact hc.measurable
  have hgm : Measurable g := by
    have hh := hEm.comp ((hYm.comp measurable_fst).prodMk measurable_snd.real_toNNReal)
    exact Measurable.ite (measurableSet_lt (α:=ℝ≥0∞) (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      (hId.comp ((hU.min hD).comp measurable_fst)))
      ((by fun_prop : Measurable (fun w : Ω×ℝ => Real.exp (-q*w.2))).mul
        (hH.comp (measurable_const.add hh))) measurable_const
  have hMeas : Measurable (fun w => ∫ t in Ici (0:ℝ),g (w,t) ∂(volume : Measure ℝ)) :=
    hgm.stronglyMeasurable.integral_prod_right'.measurable
  have hS (w : Ω) : MeasurableSet (S w) :=
    measurableSet_lt (α:=ℝ≥0∞) (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) (measurable_const (a:=(min (U w) (D w):ℝ≥0∞)))
  have hEq (w : Ω) : (∫ t in Ici (0:ℝ)∩S w,Real.exp (-q*t)*H (x+E (Y w,t.toNNReal)) ∂volume)=
      (∫ t in Ici (0:ℝ),g (w,t) ∂(volume : Measure ℝ)) := by
    rw [inter_comm,← Measure.restrict_restrict (hS w),← integral_indicator (hS w)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      change ((S w).indicator _ t) = _
      by_cases h : t∈S w
      · rw [indicator_of_mem h]; exact (if_pos h).symm
      · rw [indicator_of_notMem h]; exact (if_neg h).symm)
  change (∫ w, ∫ t in Ici (0:ℝ)∩S w, Real.exp (-q*t)*H (x+E (Y w,t.toNNReal)) ∂volume ∂P)=∫ y in Ioo (0:ℝ) a,killedIntervalDensity W a x y*H y ∂volume
  simp_rw [hEq,← Noba2021.Bridges.measurableIntegralCompletion P _ hMeas]
  obtain ⟨hXm,hTm⟩ := Noba2021.Bridges.classicalCoreKilledClockAndPathMeasurable N a x
  rw [← Noba2021.Bridges.classicalKilledOccupancyTestReal P.completion (shifted N.X x)
    hXm a q W hc x Q hQ hDen hK hTm H hH (fun y => (hB y).1) (fun y => (hB y).2) hq]
  apply integral_congr_ae
  have hUD' : ∀ᵐ ω ∂P.completion, U ω=firstAbove (fun t (_ : Unit) => x+Y ω t) a () ∧
      D ω=firstBelow (fun t (_ : Unit) => x+Y ω t) 0 () := hUD
  filter_upwards [hUD',hN] with w hd hY
  have hYeq : ∀ t, ContinuousWithinAt (Y w) (Ici t) t := by
    have he : Y w=fun t => N.X t w := funext (fun t => (hY t).symm)
    rw [he]
    exact N.rightCont w
  have hUP : U w = tauPlus (shifted N.X x) a w := by
    rw [hd.1]
    simp only [firstAbove,tauPlus,shifted,hY,Set.mem_ofPred_eq,and_comm,eq_comm]
  have hDP : D w = tauMinus (shifted N.X x) 0 w := by
    rw [hd.2]
    simp only [firstBelow,tauMinus,shifted,hY,Set.mem_ofPred_eq,and_comm,eq_comm]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only [g]
  rw [hUP,hDP,min_comm,hE _ hYeq t.toNNReal,← hY]
  rfl
