-- Prove2me | Theorems.hex_1b.hex_5b.Thm_PolyaBridge_InverseOperator_closed
-- name    : PolyaBridge.InverseOperator.closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:29:29.003766+00:00
-- url     : https://prove2.me/theorems/1b5b1af0-17a4-50a8-89ee-12a290537215
-- title:
--   Inverse Operator: closed
-- statement:
--   The Inverse Operator construction uses the closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4949-L4951
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L4949-L4951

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
open PolyaBridge PolyaBridge.InverseOperator
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

theorem PolyaBridge.InverseOperator.closed (K : H →L[ℝ] H) (hKinj : Function.Injective K)
    (hKsym : K.IsSymmetric) (hKdense : DenseRange K) : (operator K).IsClosed := by sorry
