-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.local_subcritical_reciprocal_integrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:49:06.28196+00:00
-- url     : https://prove2.me/submissions/721c4c9f-cc5c-4f94-ac9c-707a60fb2081

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_00.hex_5a.Thm_Kyprianou_Ch10_Grey_local_subcritical_reciprocal_comparison
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0) (ρ : ℝ)
    (hr : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hp : 0 < ρ) :
    (∃ ε : Time, 0 < ε ∧ (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ),
      ENNReal.ofReal (1/(ρ*s) - 1/Mechanism.psi T s.toNNReal) ∂volume) < ⊤) ↔
    (∃ ε : Time, 0 < ε ∧ (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ),
      ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s)/s^2) ∂volume) < ⊤) := by
  let R := fun s : ℝ => ENNReal.ofReal (1/(ρ*s) - 1/Mechanism.psi T s.toNNReal)
  let D := fun s : ℝ => ENNReal.ofReal ((Mechanism.psi T s.toNNReal - ρ*s)/s^2)
  obtain ⟨δ,hδ,hCmp⟩ := Kyprianou.Ch10.Grey.local_subcritical_reciprocal_comparison T hk ρ hr hp
  let a : Mass := ENNReal.ofReal (2*ρ^2)
  let b : Mass := ENNReal.ofReal ((ρ^2)⁻¹)
  have hDR (s : ℝ) (hs : 0 < s) (hL : s < (δ : ℝ)) : D s ≤ a * R s := by
    obtain ⟨_,hLo,_⟩ := hCmp s hs hL
    have h : 0 < 2*ρ^2 := by positivity
    rw [← ENNReal.ofReal_mul h.le]
    exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using (div_le_iff₀ h).mp hLo)
  have hRD (s : ℝ) (hs : 0 < s) (hL : s < (δ : ℝ)) : R s ≤ b * D s := by
    obtain ⟨_,_,hHi⟩ := hCmp s hs hL
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg ρ))]
    exact ENNReal.ofReal_le_ofReal (by simpa [div_eq_mul_inv,mul_comm] using hHi)
  have hShrink (F G : ℝ → Mass) (c : Mass) (hc : c ≠ ⊤)
      (h : ∀ s : ℝ, 0 < s → s < (δ : ℝ) → F s ≤ c * G s)
      (hEx : ∃ ε : Time, 0 < ε ∧ (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ), G s ∂volume) < ⊤) :
      ∃ ε : Time, 0 < ε ∧ (∫⁻ s in Ioc (0 : ℝ) (ε : ℝ), F s ∂volume) < ⊤ := by
    obtain ⟨ε,hε,hεI⟩ := hEx
    let e := min ε (δ/2)
    have hE : 0 < e := lt_min hε (by positivity)
    have hEd : (e : ℝ) < (δ : ℝ) := by
      have he : e ≤ δ/2 := min_le_right _ _
      have hD : 0 < (δ : ℝ) := by exact_mod_cast hδ
      have hER : (e : ℝ) ≤ (δ : ℝ)/2 := by exact_mod_cast he
      linarith
    refine ⟨e,hE,?_⟩
    calc
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) (e : ℝ), c * G s ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
        exact h s hs.1 (hs.2.trans_lt hEd)
      _ = c * ∫⁻ s in Ioc (0 : ℝ) (e : ℝ), G s ∂volume := lintegral_const_mul' c G hc
      _ ≤ c * ∫⁻ s in Ioc (0 : ℝ) (ε : ℝ), G s ∂volume := by
        refine mul_le_mul' le_rfl (lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl)
        exact Ioc_subset_Ioc_right (by exact_mod_cast (min_le_left ε (δ/2)))
      _ < ⊤ := ENNReal.mul_lt_top hc.lt_top hεI
  exact ⟨hShrink D R a ENNReal.ofReal_ne_top hDR, hShrink R D b ENNReal.ofReal_ne_top hRD⟩
