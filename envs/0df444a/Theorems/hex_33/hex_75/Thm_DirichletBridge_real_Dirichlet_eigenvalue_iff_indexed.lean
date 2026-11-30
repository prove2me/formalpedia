-- Prove2me | Theorems.hex_33.hex_75.Thm_DirichletBridge_real_Dirichlet_eigenvalue_iff_indexed
-- name    : DirichletBridge.real_Dirichlet_eigenvalue_iff_indexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:00.825732+00:00
-- url     : https://prove2.me/theorems/33759cef-dbbf-5357-9291-1b428d2fc742
-- title:
--   Dirichlet Bridge: real Dirichlet eigenvalue iff indexed
-- statement:
--   The Dirichlet Bridge construction uses the real Dirichlet eigenvalue iff indexed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8472-L8495
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L8472-L8495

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

theorem DirichletBridge.real_Dirichlet_eigenvalue_iff_indexed (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : 0 < lam) :
    (∃ x : DomainL2 Ω, x ≠ 0 ∧
      x ∈ PolyaBridge.partialEigenspace (dirichletOperator Ω hbdd) lam) ↔
      ∃ j : ℕ, 1 ≤ j ∧ spectralDirichletEigenvalue Ω hbdd j = lam := by sorry
