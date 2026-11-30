-- Prove2me | Theorems.hex_15.hex_78.Thm_DirichletBridge_countingSet_finite_of_growth
-- name    : DirichletBridge.countingSet_finite_of_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:14.642205+00:00
-- url     : https://prove2.me/theorems/1578e46b-784b-5d93-b646-b1aa61db081e
-- title:
--   Dirichlet Bridge: counting Set finite of growth
-- statement:
--   The Dirichlet Bridge construction uses the counting Set finite of growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3772-L3784
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3772-L3784

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real

theorem DirichletBridge.countingSet_finite_of_growth (eig : ℕ → ℝ) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (hbound : ∀ j, 1 ≤ j → c * j < a * eig j) (E : ℝ) :
    (countingSet eig E).Finite := by sorry
