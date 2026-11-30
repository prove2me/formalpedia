-- Prove2me | Theorems.hex_2f.hex_67.Thm_DirichletBridge_count_strict_of_growth
-- name    : DirichletBridge.count_strict_of_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:17.976748+00:00
-- url     : https://prove2.me/theorems/2f67302d-d2b1-51b9-9b5d-9be9595442af
-- title:
--   Dirichlet Bridge: count strict of growth
-- statement:
--   The Dirichlet Bridge construction uses the count strict of growth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3786-L3812
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3786-L3812

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real

theorem DirichletBridge.count_strict_of_growth (eig : ℕ → ℝ) (hmono : Monotone eig)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hbound : ∀ j, 1 ≤ j → c * j < a * eig j) {E : ℝ} (hE : 0 < E) :
    c * count eig E < a * E := by sorry
