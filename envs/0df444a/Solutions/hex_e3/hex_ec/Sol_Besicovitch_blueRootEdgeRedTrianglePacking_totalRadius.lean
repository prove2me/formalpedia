-- Prove2me | solution 1 for Besicovitch.blueRootEdgeRedTrianglePacking_totalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:15.320647+00:00
-- url     : https://prove2.me/submissions/7992e1d1-98dc-4531-8c6f-a32cb557e83f

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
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
theorem _root_.solution
    (configuration : SixPointConfiguration E) (blueLabel : SixPointLabel)
    (hblueLabel : blueLabel ≠ .root) {R x : ℝ}
    (hRdist : dist (configuration .blue .root) (configuration .blue blueLabel) = R)
    (hR_one : R ≤ 1) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hredLeft : dist (configuration .red .root) (configuration .red .left) ≤ 1)
    (hredRight : dist (configuration .red .root) (configuration .red .right) ≤ 1) :
    (blueRootEdgeRedTrianglePacking configuration blueLabel hblueLabel hRdist hR_one hx_zero hx_R
      hredLeft hredRight).totalRadius = R +
      (dist (configuration .red .root) (configuration .red .left) +
        dist (configuration .red .root) (configuration .red .right) +
          dist (configuration .red .left) (configuration .red .right)) / 2 := by
  let packing := blueRootEdgeRedTrianglePacking configuration blueLabel hblueLabel hRdist
    hR_one hx_zero hx_R hredLeft hredRight
  let value : SixPointIndex → ℝ
    | (.red, label) => canonicalTriangleRadius (configuration .red .root)
        (configuration .red .left) (configuration .red .right) label
    | (.blue, .root) => x
    | (.blue, label) => if label = blueLabel then R - x else 0
  rw [SixPointPacking.totalRadius]
  calc
    _ = ∑ i ∈ packing.support.attach, value i := by
      apply Finset.sum_congr rfl
      rintro ⟨⟨color, label⟩, hi⟩ -
      cases color <;> cases label <;>
        simp [blueRootEdgeRedTrianglePacking, value] at hi ⊢ <;> simp_all
    _ = ∑ i ∈ packing.support, value i := Finset.sum_attach _ _
    _ = _ := by
      cases blueLabel
      · exact (hblueLabel rfl).elim
      · simp [packing, blueRootEdgeRedTrianglePacking, value, canonicalTriangleRadius]
        ring
      · simp [packing, blueRootEdgeRedTrianglePacking, value, canonicalTriangleRadius]
        ring
end Besicovitch
