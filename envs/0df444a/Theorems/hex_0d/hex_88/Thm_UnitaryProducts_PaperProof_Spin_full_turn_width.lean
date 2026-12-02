-- Prove2me | Theorems.hex_0d.hex_88.Thm_UnitaryProducts_PaperProof_Spin_full_turn_width
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:29:16.758064+00:00
-- url     : https://prove2.me/theorems/0d88cb2b-d9b3-5a57-ac70-d73d816e99fb
-- title:
--   Spin: full turn width
-- statement:
--   The resonant example really satisfies a spectral-width bound of 2π at
--   every parameter, so its nonvanishing error tests the proposed closed boundary.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinConsequences.lean#L72-L86
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinConsequences.lean#L72-L86

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_9d.hex_89.Def_UnitaryProducts_PaperProof_SpinConsequences
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Complex Real Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
open UnitaryProducts.PaperProof.Spin

theorem UnitaryProducts.PaperProof.Spin.full_turn_width (θ s : ℝ) (i j : Fin 2) :
    |(family_hermitian (2 * π) θ s).eigenvalues i -
      (family_hermitian (2 * π) θ s).eigenvalues j| ≤ 2 * π := by sorry
