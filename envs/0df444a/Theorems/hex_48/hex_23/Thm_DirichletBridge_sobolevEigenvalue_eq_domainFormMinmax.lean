-- Prove2me | Theorems.hex_48.hex_23.Thm_DirichletBridge_sobolevEigenvalue_eq_domainFormMinmax
-- name    : DirichletBridge.sobolevEigenvalue_eq_domainFormMinmax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:20.577151+00:00
-- url     : https://prove2.me/theorems/48239e85-b796-4e07-8ebc-c69bfad50ce6
-- title:
--   Dirichlet Bridge: sobolev Eigenvalue eq domain Form Minmax
-- statement:
--   The Dirichlet Bridge construction uses the sobolev Eigenvalue eq domain Form Minmax property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5696-L5700
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5696-L5700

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
open DirichletBridge
open scoped InnerProductSpace

theorem DirichletBridge.sobolevEigenvalue_eq_domainFormMinmax (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (j : ℕ) : sobolevEigenvalue Ω j =
      PolyaBridge.CoreMinmax.formMinmaxOn (energyForm Ω) (inclusion Ω) ⊤ j := by sorry
