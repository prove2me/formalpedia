-- Prove2me | solution 1 for DirichletBridge.complexDirichletResolventZero_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:44:25.645143+00:00
-- url     : https://prove2.me/submissions/3235335a-cb3f-4d73-b89d-27e918daa021

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_0c.hex_b0.Thm_DirichletBridge_dirichletResolventZero_compact
public import Theorems.hex_2d.hex_45.Thm_DirichletBridge_finrank_complexified_compact_eigenspace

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
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (μ : ℝ) (hμ : μ ≠ 0) :
    Module.finrank ℂ
        (Module.End.eigenspace (complexDirichletResolventZero Ω hbdd).toLinearMap (μ : ℂ)) =
      Module.finrank ℝ (Module.End.eigenspace (dirichletResolventZero Ω hbdd).toLinearMap μ) :=
  finrank_complexified_compact_eigenspace Ω (dirichletResolventZero Ω hbdd)
    (dirichletResolventZero_compact Ω hopen hbdd) μ hμ
end DirichletBridge
