-- Prove2me | solution 1 for KLP2012.Bridges.capPostHorizonCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:51:38.076585+00:00
-- url     : https://prove2.me/submissions/d4dd4a36-0838-466c-9138-58bcf590a709

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_83.hex_69.Thm_KLP2012_Bridges_strictRuinDeterministicRestart
import Theorems.hex_71.hex_95.Thm_KLP2012_Bridges_delayedCashTranslate
open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (s : ℝ≥0)
    (Y : Ω → ℝ≥0 → ℝ) (q δ : ℝ)
    (F : ℝ × (ℝ≥0 → ℝ) → ℝ)
    (hTail : ∀ ω u,U (s+u) ω=U s ω+Y ω u-δ*(u:ℝ))
    (hF : ∀ ω,F (U s ω,Y ω) =
      ∫ t in {t : ℝ|0≤t ∧ ENNReal.ofReal t<
        lower (fun u (_ : Unit)=>U s ω+Y ω u-δ*(u:ℝ)) 0 ()},Real.exp (-q*t)*δ)
    (ω : Ω) :
    let A := {ω : Ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω}
    (∫ t in {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t < lower U 0 ω},Real.exp (-q*t)*δ) =
      A.indicator (fun w=>Real.exp (-q*(s:ℝ))*F (U s w,Y w)) ω := by
  intro A
  classical
  by_cases H : ω∈A
  · rw [indicator_of_mem H,hF]
    have he : lower U 0 ω = (s:ℝ≥0∞)+lower
        (fun u (_ : Unit)=>U s ω+Y ω u-δ*(u:ℝ)) 0 () := by
      rw [KLP2012.Bridges.strictRuinDeterministicRestart U 0 s ω H]
      unfold lower
      simp_rw [hTail]
    rw [he]
    exact KLP2012.Bridges.delayedCashTranslate s q δ _
  · rw [indicator_of_notMem H]
    have h : ∃ u : ℝ≥0,0<u ∧ u ≤ s ∧ U u ω<0 := by
      change ¬∀ u : ℝ≥0,0 < u → u ≤ s → 0 ≤ U u ω at H
      push_neg at H
      exact H
    obtain ⟨u,hu,hus,hUv⟩ := h
    have hRu : lower U 0 ω≤(s:ℝ≥0∞) :=
      ((iInf_le _ u).trans (iInf_le _ ⟨hu,hUv⟩)).trans (ENNReal.coe_le_coe.mpr hus)
    have e : {t : ℝ | (s:ℝ)<t ∧ ENNReal.ofReal t<lower U 0 ω}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht,hT⟩
      have ht0 : 0≤t := s.2.trans ht.le
      have hlt : (s:ℝ≥0∞)<ENNReal.ofReal t := by
        rw [ENNReal.ofReal_eq_coe_nnreal ht0]
        exact ENNReal.coe_lt_coe.mpr (by
          apply NNReal.coe_lt_coe.mp
          change (s:ℝ)<t
          exact ht)
      exact (hT.trans_le hRu).not_gt hlt
    rw [e]
    simp
