-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_exponential_ito_mesh_mgf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:15:14.821686+00:00
-- url     : https://prove2.me/submissions/0ada33b0-5669-4c22-bf0e-5cb7238e8f7e

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_62.hex_1e.Thm_Kyprianou_Ch08_StageB_source_gou_weighted_partition_exponential_moment

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch08
open scoped NNReal BigOperators
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (r v : ℝ) (hv : 0 ≤ v) (t : ℝ≥0) (n : ℕ) :
    let Z w := v*Real.exp (-r*(t:ℝ))*gouItoApprox D.X r n t w
    let R := ∑ k ∈ Finset.range (n+1), ((t:ℝ)/((n:ℝ)+1)) *
      ψ (v * Real.exp (-r*((t:ℝ)-(t:ℝ)*((k:ℝ)/((n:ℝ)+1)))))
    Integrable (fun w => Real.exp (Z w)) P ∧
      (∫ w, Real.exp (Z w) ∂P) = Real.exp R := by
  let d : ℝ≥0 := (n+1 : ℕ)
  have hd : 0 < (d:ℝ) := by dsimp [d]; positivity
  let T : Fin (n+2) → ℝ≥0 := fun k => t*((k.val:ℝ≥0)/d)
  let b : Fin (n+1) → ℝ := fun i =>
    v*Real.exp (-r*((t:ℝ)-(t:ℝ)*((i.val:ℝ)/((n:ℝ)+1))))
  have hT : Monotone T := by
    intro i j h
    apply mul_le_mul_of_nonneg_left _ t.coe_nonneg
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  have hΔ (i : Fin (n+1)) :
      ((T i.succ - T i.castSucc : ℝ≥0) : ℝ) = (t:ℝ)/((n:ℝ)+1) := by
    have hle := hT (Fin.castSucc_lt_succ (i := i)).le
    rw [NNReal.coe_sub hle]
    change ((t*((((i.val+1 : ℕ):ℝ≥0)/d)):ℝ≥0):ℝ) -
      ((t*((i.val:ℝ≥0)/d):ℝ≥0):ℝ) = _
    change (t:ℝ)*((((i.val+1 : ℕ):ℝ≥0):ℝ)/(d:ℝ)) -
      (t:ℝ)*(((i.val:ℝ≥0):ℝ)/(d:ℝ)) = _
    have hd' : (d:ℝ) = (n:ℝ)+1 := by simp [d]
    rw [hd', NNReal.coe_natCast, NNReal.coe_natCast]
    push_cast
    ring
  have hb (i : Fin (n+1)) : 0 ≤ b i := mul_nonneg hv (Real.exp_nonneg _)
  have h := Kyprianou.Ch08.StageB.source_gou_weighted_partition_exponential_moment
    Ω P D ψ hψ (n+1) T hT b hb
  have hEq (w : Ω) :
      (∑ i : Fin (n+1), b i * (D.X (T i.succ) w - D.X (T i.castSucc) w)) =
      v*Real.exp (-r*(t:ℝ))*gouItoApprox D.X r n t w := by
    rw [gouItoApprox, Finset.mul_sum, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [b,T,Fin.val_succ,Fin.val_castSucc,d]
    have he : Real.exp (-r * ((t:ℝ) - (t:ℝ)*((k.val:ℝ)/((n:ℝ)+1)))) =
        Real.exp (-r*(t:ℝ))*Real.exp (r*(t:ℝ)*((k.val:ℝ)/((n:ℝ)+1))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    push_cast
    ring
  dsimp only at h
  simp_rw [hΔ] at h
  dsimp only
  rw [Finset.sum_range]
  simpa only [hEq,b] using h
