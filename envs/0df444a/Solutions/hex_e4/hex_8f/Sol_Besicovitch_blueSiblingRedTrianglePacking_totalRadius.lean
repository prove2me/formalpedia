-- Prove2me | solution 1 for Besicovitch.blueSiblingRedTrianglePacking_totalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:27.471509+00:00
-- url     : https://prove2.me/submissions/10c29903-b43a-4af9-acf1-e08f7be24252

module
public import Definitions.hex_74.hex_f6.Def_Besicovitch_SixPoint_CanonicalTriangle
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    (configuration : SixPointConfiguration E) {M y : ℝ}
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueSiblingRedTrianglePacking configuration hMdist hM hy_lower hy_upper hredLeft
      hredRight).totalRadius = M +
      (dist (configuration .red .root) (configuration .red .left) +
        dist (configuration .red .root) (configuration .red .right) +
        dist (configuration .red .left) (configuration .red .right)) / 2 := by
  let packing := blueSiblingRedTrianglePacking configuration hMdist hM hy_lower hy_upper
    hredLeft hredRight
  let value : SixPointIndex → ℝ
    | (.red, label) => canonicalTriangleRadius (configuration .red .root)
        (configuration .red .left) (configuration .red .right) label
    | (.blue, .root) => 0
    | (.blue, .left) => y
    | (.blue, .right) => M - y
  rw [SixPointPacking.totalRadius]
  calc
    _ = ∑ i ∈ packing.support.attach, value i := by
      apply Finset.sum_congr rfl
      rintro ⟨⟨color, label⟩, hi⟩ -
      cases color <;> cases label <;>
        simp [blueSiblingRedTrianglePacking, value] at hi ⊢
    _ = ∑ i ∈ packing.support, value i := Finset.sum_attach _ _
    _ = _ := by
      simp [packing, blueSiblingRedTrianglePacking, value, canonicalTriangleRadius]
      ring
end Besicovitch
