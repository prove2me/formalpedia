-- Prove2me | Theorems.hex_0d.hex_90.Thm_DirichletBridge_complex_operator_eigenspace_eq_inverse
-- name    : DirichletBridge.complex_operator_eigenspace_eq_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:13:47.289012+00:00
-- url     : https://prove2.me/theorems/0d90a8ff-48f1-5aaf-bfc6-a0635ab92504
-- title:
--   Dirichlet Bridge: complex operator eigenspace eq inverse
-- statement:
--   The Dirichlet Bridge construction uses the complex operator eigenspace eq inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8449-L8470
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8449-L8470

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

theorem DirichletBridge.complex_operator_eigenspace_eq_inverse (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (lam : ℂ) (hlam : lam ≠ 0) :
    PolyaBridge.partialEigenspace (complexDirichletOperator Ω hbdd) lam =
      Module.End.eigenspace (complexDirichletResolventZero Ω hbdd).toLinearMap lam⁻¹ := by sorry
