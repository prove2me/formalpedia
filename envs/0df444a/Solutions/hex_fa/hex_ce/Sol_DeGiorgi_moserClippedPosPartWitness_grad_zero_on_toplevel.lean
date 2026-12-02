-- Prove2me | solution 1 for DeGiorgi.moserClippedPosPartWitness_grad_zero_on_toplevel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:02.662376+00:00
-- url     : https://prove2.me/submissions/ee8fd732-0b80-4f20-ac43-37a5c0176bc4

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Theorems.hex_f1.hex_d5.Thm_DeGiorgi_positivePartSub_grad_eq_on_superlevel
import Theorems.hex_42.hex_b4.Thm_DeGiorgi_positivePartSub_grad_zero_on_sublevel
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_ed.hex_60.Thm_DeGiorgi_weakGrad_ae_eq_zero_on_zeroSet
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      N ≤ u x →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x = 0 := by
  let Ω := Metric.ball (0 : E) s
  letI : IsFiniteMeasure (volume.restrict Ω) := by
    dsimp [Ω]
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let huS : MemW1pWitness 2 u Ω :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  let huSN : MemW1pWitness 2 (fun x => u x - N) Ω := huS.sub_const Metric.isOpen_ball N
  let hw0 : MemW1pWitness 2 (positivePartSub u 0) Ω :=
    positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := s)
      hs huS 0 (moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := 0) hs hs1 hu1)
  let hwN : MemW1pWitness 2 (positivePartSub u N) Ω :=
    positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := s)
      hs huS N (moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := s) (θ := N) hs hs1 hu1)
  have h0_eq := positivePartSub_grad_eq_on_superlevel (d := d) Metric.isOpen_ball huS hw0
  have h0_zero := positivePartSub_grad_zero_on_sublevel (d := d) Metric.isOpen_ball hw0
  have hN_eq := positivePartSub_grad_eq_on_superlevel (d := d) Metric.isOpen_ball huS hwN
  have hN_zero := positivePartSub_grad_zero_on_sublevel (d := d) Metric.isOpen_ball hwN
  have hzN := huSN.weakGrad_ae_eq_zero_on_zeroSet Metric.isOpen_ball
  filter_upwards [h0_eq, h0_zero, hN_eq, hN_zero, ae_all_iff.2 hzN] with x hx0eq hx0zero hxNeq hxNzero hz hNu
  by_cases hlt : N < u x
  · have hu_pos : 0 < u x := by linarith
    ext i
    have h0i : huS.weakGrad x i = hw0.weakGrad x i := by
      exact congrArg (fun ξ : E => ξ i) (hx0eq hu_pos)
    have hNi : huS.weakGrad x i = hwN.weakGrad x i := by
      exact congrArg (fun ξ : E => ξ i) (hxNeq hlt)
    calc
      ((moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x) i
          = hw0.weakGrad x i + (-1 : ℝ) * hwN.weakGrad x i := by
              simp [moserClippedPosPartWitness, huS, hw0, hwN, MemW1pWitness.add,
                MemW1pWitness.smul]
      _ = huS.weakGrad x i + (-1 : ℝ) * huS.weakGrad x i := by rw [← h0i, ← hNi]
      _ = 0 := by ring
  · have heq : u x = N := le_antisymm (not_lt.mp hlt) hNu
    ext i
    have huSi_zero : huS.weakGrad x i = 0 := by
      have hshift_zero : huSN.weakGrad x i = 0 := by
        exact hz i (by linarith [heq])
      simpa [huSN, MemW1pWitness.sub_const] using hshift_zero
    have hNi : hwN.weakGrad x i = 0 := by
      have hxNarg : u x ≤ N := by
        rw [heq]
      exact congrArg (fun ξ : E => ξ i) (hxNzero hxNarg)
    have h0i : hw0.weakGrad x i = 0 := by
      by_cases hN0 : N = 0
      · subst hN0
        have hu_nonpos : u x ≤ 0 := by simpa using heq.le
        exact congrArg (fun ξ : E => ξ i) (hx0zero hu_nonpos)
      · have hN_pos : 0 < N := lt_of_le_of_ne hN (by simpa [eq_comm] using hN0)
        have hu_pos : 0 < u x := by linarith [heq, hN_pos]
        have h0eqi : huS.weakGrad x i = hw0.weakGrad x i := by
          exact congrArg (fun ξ : E => ξ i) (hx0eq hu_pos)
        linarith
    calc
      ((moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x) i
          = hw0.weakGrad x i + (-1 : ℝ) * hwN.weakGrad x i := by
              simp [moserClippedPosPartWitness, huS, hw0, hwN, MemW1pWitness.add,
                MemW1pWitness.smul]
      _ = 0 + (-1 : ℝ) * 0 := by rw [h0i, hNi]
      _ = 0 := by ring
end DeGiorgi
