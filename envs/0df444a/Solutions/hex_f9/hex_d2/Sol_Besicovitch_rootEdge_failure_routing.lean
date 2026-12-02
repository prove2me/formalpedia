-- Prove2me | solution 1 for Besicovitch.rootEdge_failure_routing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:32.905086+00:00
-- url     : https://prove2.me/submissions/8360aed3-61b6-4c91-adfe-401e9d8c88bb

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Definitions.hex_e8.hex_b1.Def_Besicovitch_SixPoint_SiblingTriangle
public import Definitions.hex_2a.hex_8b.Def_Besicovitch_SixPoint_RootEdge
public import Theorems.hex_5e.hex_f0.Thm_Besicovitch_exists_rootEdge_split_iff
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
theorem _root_.solution {R M T : ℝ}
    {rootReach childReach : SixPointLabel → ℝ} (hR : 0 ≤ R)
    (hfail : ∀ x : ℝ, 0 ≤ x → x ≤ R →
      T < rootEdgeSplitDiameter R M x rootReach childReach) :
    T < 2 * M ∨ (∃ label, T < rootReach label) ∨
      (∃ label, T < childReach label) ∨
      ∃ rootLabel childLabel,
        2 * T < R + rootReach rootLabel + childReach childLabel := by
  by_contra hrouting
  simp only [not_or, not_exists, not_lt] at hrouting
  rcases hrouting with ⟨hsame, hroot, hchild, hbalanced⟩
  obtain ⟨x, hx_zero, hx_R, hdiameter⟩ :=
    (exists_rootEdge_split_iff hR).2 ⟨hsame, hroot, hchild, hbalanced⟩
  exact (not_lt_of_ge hdiameter) (hfail x hx_zero hx_R)
end Besicovitch
