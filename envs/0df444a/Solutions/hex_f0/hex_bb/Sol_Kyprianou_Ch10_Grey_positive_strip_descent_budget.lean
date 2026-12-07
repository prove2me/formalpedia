-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_strip_descent_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:49:33.561041+00:00
-- url     : https://prove2.me/submissions/be4015a2-36fe-40d4-afac-a38b98da5639

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_66.hex_6b.Thm_Kyprianou_Ch10_Grey_flow_separation_on_nonzero_strip
import Theorems.hex_bc.hex_ef.Thm_Kyprianou_Ch10_Grey_continuous_path_crosses_strip_on_subinterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Interval Topology
open Kyprianou.Ch10

theorem solution
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {a b t : ℝ}
    (ht : 0 ≤ t) (hab : a < b) (hθ : b ≤ (θ : ℝ)) (hf : u t θ ≤ a)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc a b))
    (hpos : ∀ v ∈ Icc a b, 0 < Mechanism.psi T (Real.toNNReal v)) :
    (∫ v in a..b, (Mechanism.psi T (Real.toNNReal v))⁻¹) ≤ t := by
  have hcont : ContinuousOn (fun r => u r θ) (Icc 0 t) := by
    intro r hr
    exact ((hu.2 r hr.1 θ).2.continuousWithinAt).mono (fun _ hz => hz.1)
  obtain ⟨s,r,hs,hsr,hrt,hfs,hfr,hstrip⟩ :=
    Kyprianou.Ch10.Grey.continuous_path_crosses_strip_on_subinterval
      (fun z => -u z θ) ht hcont.neg (by rw [hu.1]; exact neg_le_neg hθ)
      (neg_lt_neg hab) (neg_le_neg hf)
  have hstrip' (v : ℝ) (hv : v ∈ Icc s r) : u v θ ∈ Icc a b :=
    ⟨neg_le_neg_iff.mp (hstrip v hv).2, neg_le_neg_iff.mp (hstrip v hv).1⟩
  have hsep := Kyprianou.Ch10.Grey.flow_separation_on_nonzero_strip T u hu θ hab.le hs
    hsr.le hψ (fun v hv => (hpos v hv).ne') hstrip'
  have hfs' : u s θ = b := neg_injective hfs
  have hfr' : u r θ = a := neg_injective hfr
  rw [hfs',hfr', intervalIntegral.integral_symm a b] at hsep
  simp only [inv_neg, intervalIntegral.integral_neg, neg_neg] at hsep
  rw [hsep]
  linarith
