-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.contDiffOneFromOneSidedFit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:57:38.133329+00:00
-- url     : https://prove2.me/submissions/8dd31ecb-46ec-4f65-a0b7-69c1450c4959

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.LeftRightNhds

open Set Filter
open scoped Topology
noncomputable section

theorem solution (f : ℝ → ℝ)
    (hl : ContDiffOn ℝ 1 f (Iic 0)) (hr : ContDiffOn ℝ 1 f (Ici 0))
    (h0 : DifferentiableAt ℝ f 0) : ContDiff ℝ 1 f := by
  have hd : Differentiable ℝ f := by
    intro x
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · exact (hl.differentiableOn (by norm_num) x hx.le).differentiableAt (Iic_mem_nhds hx)
    · exact h0
    · exact (hr.differentiableOn (by norm_num) x hx.le).differentiableAt (Ici_mem_nhds hx)
  have hl' : ContinuousOn (deriv f) (Iic 0) := by
    apply (hl.continuousOn_derivWithin (uniqueDiffOn_Iic 0) (by norm_num)).congr
    intro x hx
    exact (hd x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 x hx) |>.symm
  have hr' : ContinuousOn (deriv f) (Ici 0) := by
    apply (hr.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)).congr
    intro x hx
    exact (hd x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx) |>.symm
  have Hu : Iic (0:ℝ) ∪ Ici 0 = univ := by ext x; simp [le_total x 0]
  have H := hl'.union_of_isClosed hr' isClosed_Iic isClosed_Ici
  rw [Hu,continuousOn_univ] at H
  exact contDiff_one_iff_deriv.mpr ⟨hd,H⟩
