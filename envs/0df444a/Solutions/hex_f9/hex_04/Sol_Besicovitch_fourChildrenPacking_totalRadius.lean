-- Prove2me | solution 1 for Besicovitch.fourChildrenPacking_totalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:55:58.690602+00:00
-- url     : https://prove2.me/submissions/f507f625-e4c0-4fe8-a9f5-64ae1b130827

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    (configuration : SixPointConfiguration E) {L M x y : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1) :
    (fourChildrenPacking configuration hLdist hMdist hL hx_lower hx_upper hM hy_lower
      hy_upper).totalRadius = L + M := by
  let packing := fourChildrenPacking configuration hLdist hMdist hL hx_lower hx_upper hM
    hy_lower hy_upper
  let value : SixPointIndex → ℝ
    | (.red, .root) | (.blue, .root) => 0
    | (.red, .left) => x
    | (.red, .right) => L - x
    | (.blue, .left) => y
    | (.blue, .right) => M - y
  rw [SixPointPacking.totalRadius]
  calc
    _ = ∑ i ∈ packing.support.attach, value i := by
      apply Finset.sum_congr rfl
      rintro ⟨⟨color, label⟩, hi⟩ -
      cases color <;> cases label <;>
        simp [fourChildrenPacking, value] at hi ⊢
    _ = ∑ i ∈ packing.support, value i := Finset.sum_attach _ _
    _ = _ := by
      simp [packing, fourChildrenPacking, value]
      ring
end Besicovitch
