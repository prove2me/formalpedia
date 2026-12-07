-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_root_equals_right_inverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:13:54.483226+00:00
-- url     : https://prove2.me/submissions/dacb643b-f012-4f34-8711-44423800b176

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Convex.Slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hk : T.killing = 0)
    (q r : Time) (hq : 0 < q) (hr : Mechanism.psi T r = (q : ℝ)) :
    Progeny.rightInverse (Mechanism.psi T) q = (r : Mass) := by
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr0 : 0 < r := by
    by_contra! hn
    have he : r = 0 := le_antisymm hn zero_le
    rw [he,h0] at hr
    exact hqR.ne' hr.symm
  have hconv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  rw [Progeny.rightInverse_positive _ _ hq.ne']
  apply le_antisymm
  · apply sInf_le
    exact ⟨r,hr.ge,rfl⟩
  · apply le_sInf
    rintro _ ⟨θ,hθ,rfl⟩
    apply ENNReal.coe_le_coe.mpr
    by_contra! H
    change (q : ℝ) ≤ Mechanism.psi T θ at hθ
    by_cases hz : θ = 0
    · rw [hz,h0] at hθ
      exact hqR.not_ge hθ
    have hθ0 : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hz)
    have hθr : (θ : ℝ) < (r : ℝ) := by exact_mod_cast H
    have h := hconv.secant_mono_aux1 (x := (0 : ℝ)) (y := (θ : ℝ)) (z := (r : ℝ))
      (by simp) r.coe_nonneg hθ0 hθr
    simp only [Real.toNNReal_coe,Real.toNNReal_zero,h0,hr,sub_zero,mul_zero,zero_add] at h
    have hθ' : (q : ℝ) ≤ Mechanism.psi T θ := hθ
    have hrR : 0 ≤ (r : ℝ) := r.coe_nonneg
    have hmid := (mul_le_mul_of_nonneg_left hθ' hrR).trans h
    exact (mul_lt_mul_of_pos_right hθr hqR).not_ge hmid
