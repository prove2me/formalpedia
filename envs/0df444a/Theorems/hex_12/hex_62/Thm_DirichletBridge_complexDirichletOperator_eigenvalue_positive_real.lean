-- Prove2me | Theorems.hex_12.hex_62.Thm_DirichletBridge_complexDirichletOperator_eigenvalue_positive_real
-- name    : DirichletBridge.complexDirichletOperator_eigenvalue_positive_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:44:38.603484+00:00
-- url     : https://prove2.me/theorems/12626187-880c-5812-bd70-e96da51710e0
-- title:
--   Dirichlet Bridge: complex Dirichlet Operator eigenvalue positive real
-- statement:
--   Every eigenvalue of the actual complex partial operator is real and
--   strictly positive, including eigenvalues initially given as arbitrary complex
--   numbers. Thus no zero, negative or nonreal eigenvalues are omitted by the
--   positive-real spectral indexing.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8349-L8389
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8349-L8389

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
open DirichletBridge
open scoped InnerProductSpace

theorem DirichletBridge.complexDirichletOperator_eigenvalue_positive_real (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (lam : ℂ)
    (u : (complexDirichletOperator Ω hbdd).domain)
    (hu0 : (u : ComplexDomainL2 Ω) ≠ 0)
    (hu : complexDirichletOperator Ω hbdd u = lam • (u : ComplexDomainL2 Ω)) :
    (lam.re : ℂ) = lam ∧ 0 < lam.re := by sorry
