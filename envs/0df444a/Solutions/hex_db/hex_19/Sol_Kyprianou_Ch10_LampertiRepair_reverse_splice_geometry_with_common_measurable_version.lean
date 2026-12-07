-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_splice_geometry_with_common_measurable_version
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:52:10.136316+00:00
-- url     : https://prove2.me/submissions/04e925c8-29b4-43c3-8a49-c6c30f68e59c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_92.hex_9e.Thm_Kyprianou_Ch10_LampertiRepair_measurable_zero_splice_clock_from_countable_observations

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Time → Ω → Mass) (hU : Measurable (fun u : Time × Ω => U u.1 u.2))
    (L : Ω → Mass) (Z : Ω → Bool) (x : Time) (hx : 0 < x)
    (hGeom : ∀ᵐ w ∂P, U 0 w = (x : Mass) ∧
      (∀ t : Time, (t : Mass) < L w → U t w ≠ 0 ∧ U t w ≠ ⊤) ∧
      (∀ t : Time, L w ≤ (t : Mass) → U t w = if Z w then 0 else ⊤)) :
    ∃ (V : Time → Ω → Mass) (L' L₀ : Ω → Mass) (Z' : Ω → Bool),
      Measurable (fun u : Time × Ω => V u.1 u.2) ∧ Measurable L₀ ∧
      (∀ᵐ w ∂P, (∀ t, V t w = U t w) ∧ L' w = L w ∧ Z' w = Z w) ∧
      (∀ w, V 0 w = (x : Mass)) ∧
      (∀ w, L₀ w = if Z' w then L' w else ⊤) ∧
      (∀ w (t : Time), (t : Mass) < L' w → V t w ≠ 0 ∧ V t w ≠ ⊤) ∧
      (∀ w (t : Time), L' w ≤ (t : Mass) → V t w = if Z' w then 0 else ⊤) ∧
      (∀ w (t : Time), L₀ w ≠ ⊤ → V t w ≠ ⊤) ∧
      (∀ w (a b : Time), a ≤ b → V a w = ⊤ → V b w = ⊤) ∧
      (∀ w (t : Time), V t w = 0 ↔ L₀ w ≤ (t : Mass)) := by
  classical
  let LZ (w : Ω) : Mass := if Z w then L w else ⊤
  have hLZ : ∀ᵐ w ∂P, ∀ t : Time, U t w = 0 ↔ LZ w ≤ (t : Mass) := by
    filter_upwards [hGeom] with w hw
    intro t
    by_cases h : L w ≤ (t : Mass)
    · rw [hw.2.2 t h]
      cases hz : Z w <;> simp [LZ,h,hz,ENNReal.coe_ne_top]
    · have h' := (hw.2.1 t (lt_of_not_ge h)).1
      cases hz : Z w <;> simp [LZ,h,hz,h',ENNReal.coe_ne_top]
  obtain ⟨B,hBm,hB⟩ := Kyprianou.Ch10.LampertiRepair.measurable_zero_splice_clock_from_countable_observations P U
    (fun t => hU.comp (measurable_const.prodMk measurable_id)) LZ hLZ
  let C : Set Ω := {w | U 0 w = (x : Mass) ∧
      (∀ t : Time, (t : Mass) < L w → U t w ≠ 0 ∧ U t w ≠ ⊤) ∧
      (∀ t : Time, L w ≤ (t : Mass) → U t w = if Z w then 0 else ⊤) ∧ B w = LZ w}
  have hCa : ∀ᵐ w ∂P, w ∈ C := by
    filter_upwards [hGeom,hB] with w hw he
    exact ⟨hw.1,hw.2.1,hw.2.2,he⟩
  obtain ⟨D,hCD,hDm,hDP⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp hCa)
  let V (t : Time) (w : Ω) := if w ∈ D then (x : Mass) else U t w
  let L' (w : Ω) := if w ∈ D then (⊤ : Mass) else L w
  let Z' (w : Ω) := if w ∈ D then false else Z w
  let L₀ (w : Ω) := if w ∈ D then (⊤ : Mass) else B w
  have good (w : Ω) (hw : w ∉ D) : w ∈ C := by
    by_contra h
    exact hw (hCD h)
  have he : ∀ᵐ w ∂P, (∀ t, V t w = U t w) ∧ L' w = L w ∧ Z' w = Z w := by
    filter_upwards [mem_ae_iff.mpr (show P (Dᶜ)ᶜ = 0 by simpa using hDP)] with w hw
    simp [V,L',Z',show w ∉ D from hw]
  have hInit (w : Ω) : V 0 w = (x : Mass) := by
    by_cases h : w ∈ D
    · simp [V,h]
    · simpa [V,h] using (good w h).1
  have hCl (w : Ω) : L₀ w = if Z' w then L' w else ⊤ := by
    by_cases h : w ∈ D
    · simp [L₀,Z',h]
    · simpa [L₀,Z',L',LZ,h] using (good w h).2.2.2
  have hpre (w : Ω) (t : Time) (ht : (t : Mass) < L' w) : V t w ≠ 0 ∧ V t w ≠ ⊤ := by
    by_cases h : w ∈ D
    · simp [V,h,hx.ne',ENNReal.coe_ne_top]
    · simpa [V,h] using (good w h).2.1 t (by simpa [L',h] using ht)
  have hpost (w : Ω) (t : Time) (ht : L' w ≤ (t : Mass)) : V t w = if Z' w then 0 else ⊤ := by
    by_cases h : w ∈ D
    · simp [L',h,ENNReal.coe_ne_top] at ht
    · simpa [V,Z',h] using (good w h).2.2.1 t (by simpa [L',h] using ht)
  refine ⟨V,L',L₀,Z',measurable_const.piecewise (hDm.preimage measurable_snd) hU,
    measurable_const.piecewise hDm hBm,he,hInit,hCl,hpre,hpost,?_,?_,?_⟩
  · intro w t hF
    by_cases ht : (t : Mass) < L' w
    · exact (hpre w t ht).2
    · have hz : Z' w = true := by
        cases h : Z' w
        · exact (hF (by simp [hCl w,h])).elim
        · rfl
      rw [hpost w t (le_of_not_gt ht),hz]
      simp
  · intro w a b hab ha
    have hL : L' w ≤ (a : Mass) := by
      by_contra! h
      exact (hpre w a h).2 ha
    have hZ : Z' w = false := by
      cases h : Z' w
      · rfl
      · rw [hpost w a hL,h] at ha
        simp at ha
    rw [hpost w b (hL.trans (ENNReal.coe_le_coe.mpr hab)),hZ]
    rfl
  · intro w t
    by_cases h : L' w ≤ (t : Mass)
    · rw [hpost w t h,hCl w]
      cases hz : Z' w <;> simp [h,hz,ENNReal.coe_ne_top]
    · have hn := (hpre w t (lt_of_not_ge h)).1
      rw [hCl w]
      cases hz : Z' w <;> simp [h,hz,hn,ENNReal.coe_ne_top]
