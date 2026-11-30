-- Prove2me | solution 1 for DirichletBridge.complexInclusion_solution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:10:54.60579+00:00
-- url     : https://prove2.me/submissions/778d02c1-7618-42bb-a1b8-44a416c3d742

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hbdd : Bornology.IsBounded Ω)
    (f : ComplexDomainL2 Ω) :
    complexInclusion Ω (complexFormSolution Ω hbdd f) =
      complexDirichletResolventZero Ω hbdd f := by
  apply reL2_imL2_ext Ω
  · simp [complexFormSolution, complexDirichletResolventZero,
      dirichletResolventZero, PolyaBridge.CoerciveForm.formInverse]
  · simp [complexFormSolution, complexDirichletResolventZero,
      dirichletResolventZero, PolyaBridge.CoerciveForm.formInverse]
end DirichletBridge
