-- Prove2me | Theorems.hex_2e.hex_61.Thm_DirichletBridge_growth_of_count_strict
-- name    : DirichletBridge.growth_of_count_strict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:53:22.127762+00:00
-- url     : https://prove2.me/theorems/2e61abce-36d8-5f93-83c2-ed1a7daaa190
-- title:
--   Dirichlet Bridge: growth of count strict
-- statement:
--   The Dirichlet Bridge construction uses the growth of count strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3814-L3827
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3814-L3827

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real

theorem DirichletBridge.growth_of_count_strict (eig : ℕ → ℝ) (hmono : Monotone eig)
    (hpos : ∀ j, 1 ≤ j → 0 < eig j)
    (hfin : ∀ E, (countingSet eig E).Finite)
    {a c : ℝ} (hc : 0 < c)
    (hcount : ∀ E, 0 < E → c * count eig E < a * E) :
    ∀ j, 1 ≤ j → c * j < a * eig j := by sorry
