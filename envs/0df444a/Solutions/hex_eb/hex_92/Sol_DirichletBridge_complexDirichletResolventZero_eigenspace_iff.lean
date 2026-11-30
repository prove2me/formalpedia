-- Prove2me | solution 1 for DirichletBridge.complexDirichletResolventZero_eigenspace_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:39:26.394289+00:00
-- url     : https://prove2.me/submissions/ec5db28e-fd29-4096-b7e4-69d858215855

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ)
    (hbdd : Bornology.IsBounded Ω) (μ : ℝ) (f : ComplexDomainL2 Ω) :
    f ∈ Module.End.eigenspace (complexDirichletResolventZero Ω hbdd).toLinearMap (μ : ℂ) ↔
      reL2 Ω f ∈ Module.End.eigenspace (dirichletResolventZero Ω hbdd).toLinearMap μ ∧
      imL2 Ω f ∈ Module.End.eigenspace (dirichletResolventZero Ω hbdd).toLinearMap μ :=
  mem_complexified_eigenspace_iff Ω (dirichletResolventZero Ω hbdd) μ f
end DirichletBridge
