-- Prove2me | Theorems.hex_0d.hex_ce.Thm_DirichletBridge_dirichletOperator_form_representation
-- name    : DirichletBridge.dirichletOperator_form_representation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:31:33.670522+00:00
-- url     : https://prove2.me/theorems/0dcecac8-bca7-501d-8eae-a64655cce2d1
-- title:
--   Dirichlet Bridge: dirichlet Operator form representation
-- statement:
--   The actual defining weak equation of the Dirichlet operator, on its genuine
--   domain. No spectral or min-max equality is an assumption of this result.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5643-L5650
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5643-L5650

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

theorem DirichletBridge.dirichletOperator_form_representation (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (u : H01 Ω) (f : DomainL2 Ω) :
    (∃ hu : inclusion Ω u ∈ (dirichletOperator Ω hbdd).domain,
      dirichletOperator Ω hbdd ⟨inclusion Ω u, hu⟩ = f) ↔
      ∀ v : H01 Ω, energyForm Ω u v = ⟪f, inclusion Ω v⟫_ℝ := by sorry
