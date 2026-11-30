-- Prove2me | Theorems.hex_02.hex_13.Thm_DirichletBridge_spectralDirichletEigenvalue_has_eigenvector
-- name    : DirichletBridge.spectralDirichletEigenvalue_has_eigenvector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:36:59.323207+00:00
-- url     : https://prove2.me/theorems/0213b9c9-3b71-4dee-94c8-306f9fc3a8aa
-- title:
--   Dirichlet Bridge: spectral Dirichlet Eigenvalue has eigenvector
-- statement:
--   Each numbered value has a normalized eigenvector in the actual operator
--   domain, with the eigen-equation for the partial Dirichlet operator itself.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6517-L6539
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L6517-L6539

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
open DirichletBridge
open MeasureTheory Set Real
open scoped InnerProductSpace

theorem DirichletBridge.spectralDirichletEigenvalue_has_eigenvector (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {j : ℕ} (hj : 1 ≤ j) :
    ∃ u : (dirichletOperator Ω hbdd).domain,
      ‖(u : DomainL2 Ω)‖ = 1 ∧
      dirichletOperator Ω hbdd u = spectralDirichletEigenvalue Ω hbdd j • (u : DomainL2 Ω) := by sorry
