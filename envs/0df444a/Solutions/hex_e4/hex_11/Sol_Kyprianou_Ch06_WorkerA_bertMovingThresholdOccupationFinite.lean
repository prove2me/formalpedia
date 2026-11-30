-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertMovingThresholdOccupationFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:43:20.270046+00:00
-- url     : https://prove2.me/submissions/0d657a53-f6d9-4f61-b229-3063c17a000f

import Theorems.hex_2a.hex_5f.Thm_Kyprianou_Ch06_WorkerA_bertMovingTailThresholdIntegral
import Theorems.hex_5b.hex_58.Thm_Kyprianou_Ch06_WorkerA_bertTailLevelSetMassBound
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Small positive occupation bounds the integrated moving tail threshold. -/
theorem solution (mu : Measure Real) [SFinite mu]
    (r p : Real → Real) (hr : Measurable r)
    (T : Real) (hT : 0 < T) (hT1 : T < 1)
    (htail : ∀ x ∈ Ioo (0 : Real) 1, mu (Ici x) < ⊤)
    (hp : ∀ t ∈ Ioc (0 : Real) T, 0 ≤ p t ∧ p t ≤ 1/4)
    (hbound : ∀ t ∈ Ioc (0 : Real) T, ∀ x ∈ Ioo (0 : Real) 1, t ≤ r x →
      (1-Real.exp (-t*mu.real (Ici x)))/2 ≤ p t)
    (hocc : (∫⁻ t in Ioo (0 : Real) 1,
      ENNReal.ofReal (1/t) * ENNReal.ofReal (p t) ∂volume) < ⊤) :
    (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal (min T (r x)) ∂mu) < ⊤ := by
  rw [← Kyprianou.Ch06.WorkerA.bertMovingTailThresholdIntegral
    mu (Ioo 0 1) r hr T]
  have hb (t : Real) (ht : t ∈ Ioc (0 : Real) T) :
      mu (Ioo (0 : Real) 1 ∩ {x | t ≤ r x}) ≤ ENNReal.ofReal (4*p t/t) := by
    apply Kyprianou.Ch06.WorkerA.bertTailLevelSetMassBound
    · exact ⟨0,fun x hx => hx.1.1.le⟩
    · intro x hx
      let z := t * mu.real (Ici x)
      have hz : 0 ≤ z := mul_nonneg ht.1.le ENNReal.toReal_nonneg
      have h1 := hbound t ht x hx.1 hx.2
      have h1' : (1-Real.exp (-z))/2 ≤ p t := by simpa [z,neg_mul] using h1
      have he := Real.add_one_le_exp z
      have he' : Real.exp (-z) ≤ 1/(1+z) := by
        rw [Real.exp_neg,one_div]
        apply inv_anti₀ (by linarith)
        linarith
      have h2 : z / (1+z) ≤ 2*p t := by
        apply (div_le_iff₀ (by linarith)).2
        have heq := (le_div_iff₀ (by linarith : 0 < 1+z)).1 he'
        have hmul := mul_le_mul_of_nonneg_right h1' (show 0 ≤ 1+z by linarith)
        nlinarith only [heq,hmul]
      have h3 := (div_le_iff₀ (by linarith : 0 < 1+z)).1 h2
      have hzle : z ≤ 4*p t := by
        have hh := mul_le_mul_of_nonneg_right (show 2*p t ≤ 1/2 by linarith [(hp t ht).2]) hz
        nlinarith only [h3,hh]
      have hμ : mu.real (Ici x) ≤ 4*p t/t :=
        (le_div_iff₀ ht.1).2 (by dsimp [z] at hzle; nlinarith)
      rw [← ENNReal.ofReal_toReal (htail x hx.1).ne]
      exact ENNReal.ofReal_le_ofReal hμ
  have hle : (∫⁻ t in Ioc (0 : Real) T, mu (Ioo (0 : Real) 1 ∩ {x | t ≤ r x}) ∂volume) ≤
      ∫⁻ t in Ioo (0 : Real) 1, (4 : ENNReal) *
        (ENNReal.ofReal (1/t) * ENNReal.ofReal (p t)) ∂volume := by
    calc
      _ ≤ ∫⁻ t in Ioc (0 : Real) T, (4 : ENNReal) *
          (ENNReal.ofReal (1/t) * ENNReal.ofReal (p t)) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have h := hb t ht
        have he : ENNReal.ofReal (4*p t/t) = (4 : ENNReal) *
            (ENNReal.ofReal (1/t) * ENNReal.ofReal (p t)) := by
          rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (one_div_nonneg.mpr ht.1.le),
            ← ENNReal.ofReal_mul (by norm_num : (0 : Real) ≤ 4)]
          congr 1
          ring
        rwa [he] at h
      _ ≤ _ := lintegral_mono_set (show Ioc (0 : Real) T ⊆ Ioo 0 1 from fun t ht => ⟨ht.1,ht.2.trans_lt hT1⟩)
  apply lt_of_le_of_lt hle
  rw [lintegral_const_mul' _ _ (by norm_num : (4 : ENNReal) ≠ ⊤)]
  exact ENNReal.mul_lt_top (by norm_num) hocc
