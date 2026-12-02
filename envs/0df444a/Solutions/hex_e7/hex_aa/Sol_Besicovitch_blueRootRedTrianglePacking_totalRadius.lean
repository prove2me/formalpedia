-- Prove2me | solution 1 for Besicovitch.blueRootRedTrianglePacking_totalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:58:26.495033+00:00
-- url     : https://prove2.me/submissions/a2187f19-65dc-41c3-9ead-0a0e2f8faeed

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_f8.hex_4f.Def_Besicovitch_SixPoint_RowColumnRescue
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace Besicovitch
theorem _root_.solution (configuration : SixPointConfiguration E)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueRootRedTrianglePacking configuration hredLeft hredRight).totalRadius =
      1 + (dist (configuration .red .root) (configuration .red .left) +
        dist (configuration .red .root) (configuration .red .right) +
        dist (configuration .red .left) (configuration .red .right)) / 2 := by
  let packing := blueRootRedTrianglePacking configuration hredLeft hredRight
  let value : SixPointIndex → ℝ
    | (.red, label) => canonicalTriangleRadius (configuration .red .root)
        (configuration .red .left) (configuration .red .right) label
    | (.blue, .root) => 1
    | (.blue, .left) => 0
    | (.blue, .right) => 0
  rw [SixPointPacking.totalRadius]
  calc
    _ = ∑ i ∈ packing.support.attach, value i := by
      apply Finset.sum_congr rfl
      rintro ⟨⟨color, label⟩, hi⟩ -
      cases color <;> cases label <;>
        simp [blueRootRedTrianglePacking, value] at hi ⊢
    _ = ∑ i ∈ packing.support, value i := Finset.sum_attach _ _
    _ = _ := by
      simp [packing, blueRootRedTrianglePacking, value, canonicalTriangleRadius]
      ring
end Besicovitch
