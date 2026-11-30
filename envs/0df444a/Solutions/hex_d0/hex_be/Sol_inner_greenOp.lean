-- Prove2me | solution 1 for inner_greenOp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:44.297264+00:00
-- url     : https://prove2.me/submissions/9b86f752-435a-4eb8-82ac-b891d667872a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_e5.hex_fa.Thm_greenOp_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (f g : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) :
    ⟪greenOp ha hA f, g⟫_ℝ = ∫ w, (a w * g w) * greenPotD (fun η => a η * f η) w ∂(volume.restrict (ball (0 : ℂ) 1)) := by
  rw [inner_Lp_eq]
  refine integral_congr_ae ?_
  filter_upwards [greenOp_apply ha hA f] with w hw
  rw [hw, greenOpFun]; ring
