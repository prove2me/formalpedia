-- Prove2me | solution 1 for greenOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:35.071271+00:00
-- url     : https://prove2.me/submissions/5db3a476-d6f8-4ea0-8531-3266617bc35f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A)
    (f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) : greenOp ha hA f =ᵐ[(volume.restrict (ball (0 : ℂ) 1))] greenOpFun a f :=
  greenOpLin_apply ha hA f
