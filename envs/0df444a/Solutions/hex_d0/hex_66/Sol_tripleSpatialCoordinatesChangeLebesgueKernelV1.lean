-- Prove2me | solution 1 for tripleSpatialCoordinatesChangeLebesgueKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:07:10.503754+00:00
-- url     : https://prove2.me/submissions/a9fe1f53-cc70-4cab-b331-935cb620ad32

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem volumeSetIntegralAffineChangeV1
    (f g : ℝ → ℝ) (hf : MeasurePreserving f volume volume) (hg : Measurable g)
    (hgf : ∀ w, g (f w) = w) (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : ∀ w, w ∈ S ↔ f w ∈ T) (H : ℝ → ENNReal) (hH : Measurable H) :
    (∫⁻ w in S, H w ∂volume) = ∫⁻ z in T, H (g z) ∂volume := by
  rw [← lintegral_indicator hS, ← lintegral_indicator hT]
  have hchg := lintegral_map (μ := (volume : Measure ℝ))
    ((show Measurable (fun z : ℝ => H (g z)) from hH.comp hg).indicator hT) hf.measurable
  rw [hf.map_eq] at hchg
  rw [hchg]
  apply lintegral_congr
  intro w
  simp only [Set.indicator_apply, ← hST w, hgf w]

theorem solution
    (x : ℝ) (Au Av Ay : Set ℝ) (hu : MeasurableSet Au) (hv : MeasurableSet Av)
    (hy : MeasurableSet Ay) (K : ℝ × ℝ × ℝ → ENNReal) (hK : Measurable K) :
    (∫⁻ h : ℝ in {h | x-h ∈ Ay} ∩ Icc 0 x,
        (∫⁻ d : ℝ in {d | x-h+d ∈ Av} ∩ Ici 0,
          (∫⁻ z : ℝ in {z | z-(x-h+d) ∈ Au} ∩ Ioi (x-h+d), K (h,d,z) ∂volume) ∂volume) ∂volume)
    = ∫⁻ y : ℝ in Ay ∩ Icc 0 x,
        (∫⁻ v : ℝ in Av ∩ Ici y,
          (∫⁻ u : ℝ in Au ∩ Ioi 0, K (x-y,v-y,u+v) ∂volume) ∂volume) ∂volume := by
  have hH : Measurable (fun h : ℝ =>
      ∫⁻ d : ℝ in {d | x-h+d ∈ Av} ∩ Ici 0,
        (∫⁻ z : ℝ in {z | z-(x-h+d) ∈ Au} ∩ Ioi (x-h+d), K (h,d,z) ∂volume) ∂volume) := by
    let E : Set ((ℝ × ℝ) × ℝ) :=
      {p | p.2-(x-p.1.1+p.1.2) ∈ Au ∧ x-p.1.1+p.1.2 < p.2}
    let B : Set (ℝ × ℝ) := {p | x-p.1+p.2 ∈ Av ∧ 0 ≤ p.2}
    have he : MeasurableSet E := (hu.preimage (by fun_prop)).inter
      (measurableSet_lt (by fun_prop : Measurable (fun p : (ℝ × ℝ) × ℝ => x-p.1.1+p.1.2)) measurable_snd)
    have hb : MeasurableSet B := (hv.preimage (by fun_prop)).inter
      (measurableSet_le measurable_const measurable_snd)
    let Q (p : (ℝ × ℝ) × ℝ) := K (p.1.1,p.1.2,p.2)
    have hq : Measurable Q := hK.comp (by fun_prop)
    let I (p : ℝ × ℝ) := ∫⁻ z : ℝ, E.indicator Q (p,z) ∂volume
    have hi : Measurable I := (hq.indicator he).lintegral_prod_right'
    have hm : Measurable (fun h : ℝ => ∫⁻ d : ℝ, B.indicator I (h,d) ∂volume) :=
      (hi.indicator hb).lintegral_prod_right' 
    convert hm using 1
    funext h
    let Bd : Set ℝ := {d | x-h+d ∈ Av} ∩ Ici 0
    have hBd : MeasurableSet Bd := (hv.preimage (by fun_prop)).inter measurableSet_Ici
    rw [← lintegral_indicator hBd]
    apply lintegral_congr
    intro d
    by_cases hd : d ∈ Bd
    · have hk : (h,d) ∈ B := hd
      rw [Set.indicator_of_mem hd,Set.indicator_of_mem hk]
      let Ez : Set ℝ := {z | z-(x-h+d) ∈ Au} ∩ Ioi (x-h+d)
      have hEz : MeasurableSet Ez := (hu.preimage (by fun_prop)).inter measurableSet_Ioi
      rw [← lintegral_indicator hEz]
      apply lintegral_congr
      intro z
      change Ez.indicator (fun z => K (h,d,z)) z = E.indicator Q ((h,d),z)
      rfl
    · have hk : (h,d) ∉ B := hd
      simp only [Set.indicator_of_notMem hd,Set.indicator_of_notMem hk]
  have hn : MeasurePreserving (fun h : ℝ => -h) volume volume := by
    refine ⟨measurable_neg,?_⟩
    rw [show (fun h : ℝ => -h) = (fun h : ℝ => (-1)*h) from by funext h; simp,
      Real.map_volume_mul_left (by norm_num : (-1:ℝ) ≠ 0)]
    norm_num
  have hx : MeasurePreserving (fun h : ℝ => x-h) volume volume := by
    simpa only [sub_eq_add_neg,Function.comp_def] using
      (measurePreserving_add_left (volume : Measure ℝ) x).comp hn
  have hpre : ∀ h : ℝ, h ∈ {h : ℝ | x-h ∈ Ay} ∩ Icc 0 x ↔ x-h ∈ Ay ∩ Icc 0 x := by
    intro h
    change (x-h ∈ Ay ∧ 0 ≤ h ∧ h ≤ x) ↔ (x-h ∈ Ay ∧ 0 ≤ x-h ∧ x-h ≤ x)
    constructor <;> intro hh <;> exact ⟨hh.1, by linarith [hh.2.1,hh.2.2], by linarith [hh.2.1,hh.2.2]⟩
  have hs : MeasurableSet ({h : ℝ | x-h ∈ Ay} ∩ Icc 0 x) :=
    (hy.preimage (by fun_prop)).inter measurableSet_Icc
  rw [volumeSetIntegralAffineChangeV1 (fun h => x-h) (fun y => x-y) hx (by fun_prop)
    (by intro h; ring) ({h : ℝ | x-h ∈ Ay} ∩ Icc 0 x) (Ay ∩ Icc 0 x) hs
    (hy.inter measurableSet_Icc) hpre _ hH]
  apply lintegral_congr
  intro y
  have hxy : x-(x-y) = y := by ring
  simp only [hxy]
  let S : Set ℝ := {d | y+d ∈ Av} ∩ Ici 0
  let T : Set ℝ := Av ∩ Ici y
  let H (d : ℝ) := ∫⁻ z : ℝ in {z | z-(y+d) ∈ Au} ∩ Ioi (y+d), K (x-y,d,z) ∂volume
  have hS : MeasurableSet S := (hv.preimage (by fun_prop)).inter measurableSet_Ici
  have hT : MeasurableSet T := hv.inter measurableSet_Ici
  have hST : ∀ d : ℝ, d ∈ S ↔ y+d ∈ T := by
    intro d
    change (y+d ∈ Av ∧ 0 ≤ d) ↔ (y+d ∈ Av ∧ y ≤ y+d)
    constructor <;> intro hd <;> exact ⟨hd.1,by linarith [hd.2]⟩
  have hHD : Measurable H := by
    let E : Set (ℝ × ℝ) := {p | p.2-(y+p.1) ∈ Au ∧ y+p.1 < p.2}
    have he : MeasurableSet E := (hu.preimage (by fun_prop)).inter
      (measurableSet_lt (by fun_prop : Measurable (fun p : ℝ × ℝ => y+p.1)) measurable_snd)
    let Q (p : ℝ × ℝ) := K (x-y,p.1,p.2)
    have hq : Measurable Q := hK.comp (by fun_prop)
    have hq' : Measurable (fun d : ℝ => ∫⁻ z : ℝ, E.indicator Q (d,z) ∂volume) :=
      (hq.indicator he).lintegral_prod_right' 
    convert hq' using 1
    funext d
    unfold H
    let Ez : Set ℝ := {z | z-(y+d) ∈ Au} ∩ Ioi (y+d)
    have hEz : MeasurableSet Ez := (hu.preimage (by fun_prop)).inter measurableSet_Ioi
    rw [← lintegral_indicator hEz]
    apply lintegral_congr
    intro z
    change Ez.indicator (fun z => K (x-y,d,z)) z = E.indicator Q (d,z)
    rfl
  change (∫⁻ d in S, H d ∂volume) = ∫⁻ v : ℝ in T,
    (∫⁻ u : ℝ in Au ∩ Ioi 0, K (x-y,v-y,u+v) ∂volume) ∂volume
  rw [volumeSetIntegralAffineChangeV1 (fun d => y+d) (fun v => v-y)
    (measurePreserving_add_left volume y) (by fun_prop) (by intro d; ring)
    S T hS hT hST H hHD]
  apply lintegral_congr
  intro v
  have hyv : y+(v-y) = v := by ring
  simp only [H,hyv]
  let E : Set ℝ := {z | z-v ∈ Au} ∩ Ioi v
  have he : MeasurableSet E := (hu.preimage (by fun_prop)).inter measurableSet_Ioi
  have hE : ∀ z : ℝ, z ∈ E ↔ z-v ∈ Au ∩ Ioi (0:ℝ) := by
    intro z
    change (z-v ∈ Au ∧ v<z) ↔ (z-v ∈ Au ∧ 0<z-v)
    constructor <;> intro hz <;> exact ⟨hz.1,by linarith [hz.2]⟩
  exact volumeSetIntegralAffineChangeV1 (fun z => z-v) (fun u => u+v)
    (by simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-v))
    (by fun_prop) (by intro z; ring) E _ he (hu.inter measurableSet_Ioi) hE _
    (hK.comp (by fun_prop))
