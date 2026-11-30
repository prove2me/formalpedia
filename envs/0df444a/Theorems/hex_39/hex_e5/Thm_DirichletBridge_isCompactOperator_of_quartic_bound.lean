-- Prove2me | Theorems.hex_39.hex_e5.Thm_DirichletBridge_isCompactOperator_of_quartic_bound
-- name    : DirichletBridge.isCompactOperator_of_quartic_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:02.829777+00:00
-- url     : https://prove2.me/theorems/39e55ebd-0487-5440-86d7-d9312c016135
-- title:
--   Dirichlet Bridge: is Compact Operator of quartic bound
-- statement:
--   A quartic bound controlled by a compact operator gives a compact embedding.
--   This proves the required finite-net statement rather than assuming Rellich.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5774-L5829
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5774-L5829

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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem DirichletBridge.isCompactOperator_of_quartic_bound (J : V →L[ℝ] W) (T : W →L[ℝ] W)
    (hT : IsCompactOperator T) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ v, ‖J v‖ ^ 4 ≤ C * (‖T (J v)‖ * ‖J v‖) * ‖v‖ ^ 2) :
    IsCompactOperator J := by sorry
