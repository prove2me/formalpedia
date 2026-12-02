-- Prove2me | solution 1 for Besicovitch.redRootEdgeBlueTrianglePacking_virtualDiameter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:14.695163+00:00
-- url     : https://prove2.me/submissions/02baf4d7-3a2f-46b1-800c-75cfdd498289

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter
public import Theorems.hex_e0.hex_59.Thm_Besicovitch_canonicalTriangleRadius_left_add_right
public import Theorems.hex_66.hex_e9.Thm_Besicovitch_endpointCertificateB_coordinates
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
public import Theorems.hex_d2.hex_e4.Thm_Besicovitch_le_triangleMaximum
attribute [local simp] Besicovitch.endpointCertificateB_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates


section
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
private theorem same_color_pair_le_twice_bound {configuration : SixPointConfiguration E}
    (packing : SixPointPacking configuration) (i j : packing.support)
    (hcolor : i.1.1 = j.1.1) {bound : ℝ} (hbound : 1 ≤ bound)
    (hdist : dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤ bound) :
    dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
      packing.radius i + packing.radius j ≤ 2 * bound := by
  by_cases hij : i = j
  · subst j
    simp only [dist_self, zero_add]
    nlinarith [(packing.radius i).property.2]
  · nlinarith [packing.same_color_disjoint i j hij hcolor]
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
namespace Besicovitch
theorem _root_.solution
    (configuration : SixPointConfiguration E) (redLabel : SixPointLabel)
    (hredLabel : redLabel ≠ .root) {R M x : ℝ}
    (hRdist : dist (configuration .red .root) (configuration .red redLabel) = R)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hR_one : R ≤ 1) (hM : 1 ≤ M) (hx_zero : 0 ≤ x) (hx_R : x ≤ R)
    (hblueLeft : dist (configuration .blue .root) (configuration .blue .left) ≤ 1)
    (hblueRight : dist (configuration .blue .root) (configuration .blue .right) ≤ 1) :
    (redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist hR_one hx_zero hx_R
      hblueLeft hblueRight).virtualDiameter =
      rootEdgeSplitDiameter R M x (redRootBlueTriangleReach configuration)
        (redChildBlueTriangleReach configuration redLabel) := by
  let packing := redRootEdgeBlueTrianglePacking configuration redLabel hredLabel hRdist
    hR_one hx_zero hx_R hblueLeft hblueRight
  let target := rootEdgeSplitDiameter R M x (redRootBlueTriangleReach configuration)
    (redChildBlueTriangleReach configuration redLabel)
  have hredDist (leftLabel rightLabel : SixPointLabel)
      (hleft : (.red, leftLabel) ∈ packing.support)
      (hright : (.red, rightLabel) ∈ packing.support) :
      dist (configuration .red leftLabel) (configuration .red rightLabel) ≤ M := by
    have hleft' : leftLabel = .root ∨ leftLabel = redLabel := by
      simpa [packing, redRootEdgeBlueTrianglePacking] using hleft
    have hright' : rightLabel = .root ∨ rightLabel = redLabel := by
      simpa [packing, redRootEdgeBlueTrianglePacking] using hright
    rcases hleft' with hleft' | hleft' <;> rcases hright' with hright' | hright'
    · subst leftLabel
      subst rightLabel
      simpa using (show (0 : ℝ) ≤ M by linarith)
    · subst leftLabel
      subst rightLabel
      linarith
    · subst leftLabel
      subst rightLabel
      rw [dist_comm]
      linarith
    · subst leftLabel
      subst rightLabel
      simpa using (show (0 : ℝ) ≤ M by linarith)
  have hblueDist (leftLabel rightLabel : SixPointLabel) :
      dist (configuration .blue leftLabel) (configuration .blue rightLabel) ≤ M := by
    cases leftLabel <;> cases rightLabel
    · simpa using (show (0 : ℝ) ≤ M by linarith)
    · exact hblueLeft.trans hM
    · exact hblueRight.trans hM
    · simpa [dist_comm] using hblueLeft.trans hM
    · simpa using (show (0 : ℝ) ≤ M by linarith)
    · rw [hMdist]
    · simpa [dist_comm] using hblueRight.trans hM
    · rw [dist_comm, hMdist]
    · simpa using (show (0 : ℝ) ≤ M by linarith)
  have htwoM : 2 * M ≤ target := le_max_left _ _
  have hcrossRoot :
      x + triangleMaximum (redRootBlueTriangleReach configuration) ≤ target :=
    le_max_of_le_right (le_max_left _ _)
  have hcrossChild :
      R - x + triangleMaximum (redChildBlueTriangleReach configuration redLabel) ≤ target :=
    le_max_of_le_right (le_max_right _ _)
  have hrootRadius (hmem : (.red, .root) ∈ packing.support) :
      (packing.radius ⟨(.red, .root), hmem⟩ : ℝ) = x := by rfl
  have hchildRadius (hmem : (.red, redLabel) ∈ packing.support) :
      (packing.radius ⟨(.red, redLabel), hmem⟩ : ℝ) = R - x := by
    simp [packing, redRootEdgeBlueTrianglePacking, hredLabel]
  have hblueRadius (label : SixPointLabel) (hmem : (.blue, label) ∈ packing.support) :
      (packing.radius ⟨(.blue, label), hmem⟩ : ℝ) =
        canonicalTriangleRadius (configuration .blue .root) (configuration .blue .left)
          (configuration .blue .right) label := by
    cases label <;> rfl
  have hpair (i j : packing.support) :
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
        packing.radius i + packing.radius j ≤ target := by
    rcases i with ⟨⟨leftColor, leftLabel⟩, hleft⟩
    rcases j with ⟨⟨rightColor, rightLabel⟩, hright⟩
    cases leftColor <;> cases rightColor
    · exact (same_color_pair_le_twice_bound packing ⟨_, hleft⟩ ⟨_, hright⟩ rfl hM
        (hredDist leftLabel rightLabel hleft hright)).trans htwoM
    · have hlabel : leftLabel = .root ∨ leftLabel = redLabel := by
        simpa [packing, redRootEdgeBlueTrianglePacking] using hleft
      rcases hlabel with hlabel | hlabel
      · subst leftLabel
        rw [hrootRadius hleft, hblueRadius rightLabel hright]
        have hreach := le_triangleMaximum (redRootBlueTriangleReach configuration) rightLabel
        simp only [redRootBlueTriangleReach] at hreach
        nlinarith
      · subst leftLabel
        rw [hchildRadius hleft, hblueRadius rightLabel hright]
        have hreach :=
          le_triangleMaximum (redChildBlueTriangleReach configuration redLabel) rightLabel
        simp only [redChildBlueTriangleReach] at hreach
        nlinarith
    · have hlabel : rightLabel = .root ∨ rightLabel = redLabel := by
        simpa [packing, redRootEdgeBlueTrianglePacking] using hright
      rcases hlabel with hlabel | hlabel
      · subst rightLabel
        rw [hblueRadius leftLabel hleft, hrootRadius hright, dist_comm]
        have hreach := le_triangleMaximum (redRootBlueTriangleReach configuration) leftLabel
        simp only [redRootBlueTriangleReach] at hreach
        nlinarith
      · subst rightLabel
        rw [hblueRadius leftLabel hleft, hchildRadius hright, dist_comm]
        have hreach :=
          le_triangleMaximum (redChildBlueTriangleReach configuration redLabel) leftLabel
        simp only [redChildBlueTriangleReach] at hreach
        nlinarith
    · exact (same_color_pair_le_twice_bound packing ⟨_, hleft⟩ ⟨_, hright⟩ rfl hM
        (hblueDist leftLabel rightLabel)).trans htwoM
  apply le_antisymm
  · unfold SixPointPacking.virtualDiameter
    apply Finset.sup'_le
    intro i hi
    apply Finset.sup'_le
    intro j hj
    exact hpair i j
  · let redRoot : packing.support := ⟨(.red, .root), by
      simp [packing, redRootEdgeBlueTrianglePacking]⟩
    let redChild : packing.support := ⟨(.red, redLabel), by
      simp [packing, redRootEdgeBlueTrianglePacking]⟩
    let blueLeft : packing.support := ⟨(.blue, .left), by
      simp [packing, redRootEdgeBlueTrianglePacking]⟩
    let blueRight : packing.support := ⟨(.blue, .right), by
      simp [packing, redRootEdgeBlueTrianglePacking]⟩
    have hdiameterM : 2 * M ≤ packing.virtualDiameter := by
      have hpairM := packing.pair_le_virtualDiameter blueLeft blueRight
      rw [hblueRadius .left blueLeft.property, hblueRadius .right blueRight.property,
        hMdist] at hpairM
      nlinarith [canonicalTriangleRadius_left_add_right (configuration .blue .root)
        (configuration .blue .left) (configuration .blue .right)]
    have hrootPoint (label : SixPointLabel) :
        redRootBlueTriangleReach configuration label + x ≤ packing.virtualDiameter := by
      let blue : packing.support := ⟨(.blue, label), by
        cases label <;> simp [packing, redRootEdgeBlueTrianglePacking]⟩
      have hpairRoot := packing.pair_le_virtualDiameter redRoot blue
      rw [hrootRadius redRoot.property, hblueRadius label blue.property] at hpairRoot
      simp only [redRootBlueTriangleReach]
      linarith
    have hchildPoint (label : SixPointLabel) :
        redChildBlueTriangleReach configuration redLabel label + (R - x) ≤
          packing.virtualDiameter := by
      let blue : packing.support := ⟨(.blue, label), by
        cases label <;> simp [packing, redRootEdgeBlueTrianglePacking]⟩
      have hpairChild := packing.pair_le_virtualDiameter redChild blue
      rw [hchildRadius redChild.property, hblueRadius label blue.property] at hpairChild
      simp only [redChildBlueTriangleReach]
      linarith
    have hdiameterRoot :
        x + triangleMaximum (redRootBlueTriangleReach configuration) ≤
          packing.virtualDiameter := by
      simp only [triangleMaximum, add_max, max_le_iff]
      exact ⟨by nlinarith [hrootPoint .root], by nlinarith [hrootPoint .left],
        by nlinarith [hrootPoint .right]⟩
    have hdiameterChild :
        R - x + triangleMaximum (redChildBlueTriangleReach configuration redLabel) ≤
          packing.virtualDiameter := by
      rw [show R - x + triangleMaximum (redChildBlueTriangleReach configuration redLabel) =
        triangleMaximum (redChildBlueTriangleReach configuration redLabel) + (R - x) by ring]
      simp only [triangleMaximum, max_add, max_le_iff]
      exact ⟨hchildPoint .root, hchildPoint .left, hchildPoint .right⟩
    simp only [rootEdgeSplitDiameter, rootEdgeCrossMaximum, max_le_iff]
    exact ⟨hdiameterM, hdiameterRoot, hdiameterChild⟩
end Besicovitch
