-- Prove2me | Theorems.hex_08.hex_75.Thm_DirichletBridge_complex_real_Dirichlet_eigenvalue_iff
-- name    : DirichletBridge.complex_real_Dirichlet_eigenvalue_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:02.893134+00:00
-- url     : https://prove2.me/theorems/08755b1f-ecdc-5fb1-a7fa-36eb53093e5d
-- title:
--   Dirichlet Bridge: complex real Dirichlet eigenvalue iff
-- statement:
--   The Dirichlet Bridge construction uses the complex real Dirichlet eigenvalue iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8497-L8527
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8497-L8527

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
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace

theorem DirichletBridge.complex_real_Dirichlet_eigenvalue_iff (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : lam ≠ 0) :
    (∃ x : ComplexDomainL2 Ω, x ≠ 0 ∧
      x ∈ PolyaBridge.partialEigenspace (complexDirichletOperator Ω hbdd) (lam : ℂ)) ↔
    (∃ x : DomainL2 Ω, x ≠ 0 ∧
      x ∈ PolyaBridge.partialEigenspace (dirichletOperator Ω hbdd) lam) := by sorry
