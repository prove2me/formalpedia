-- Prove2me | Theorems.hex_18.hex_20.Thm_cs_bound
-- name    : cs_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:53.51549+00:00
-- url     : https://prove2.me/theorems/18208b35-0409-5a3b-bacd-90fd863443c9
-- title:
--   cs bound: cs bound
-- statement:
--   The cs bound construction uses the cs bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L580-L586
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L580-L586

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem cs_bound {X Y : ℂ → ℝ} (hX : MemLp X 2 (volume.restrict (ball (0 : ℂ) 1))) (hY : MemLp Y 2 (volume.restrict (ball (0 : ℂ) 1))) {bx bY : ℝ}
    (hbx0 : 0 ≤ bx) (hbY0 : 0 ≤ bY)
    (hbx : ∫ x in ball (0 : ℂ) 1, X x ^ 2 ≤ bx ^ 2) (hbY : ∫ x in ball (0 : ℂ) 1, Y x ^ 2 ≤ bY ^ 2) :
    |∫ x in ball (0 : ℂ) 1, X x * Y x| ≤ bx * bY := by sorry
