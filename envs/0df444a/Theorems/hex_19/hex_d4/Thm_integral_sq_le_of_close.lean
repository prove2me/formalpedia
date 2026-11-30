-- Prove2me | Theorems.hex_19.hex_d4.Thm_integral_sq_le_of_close
-- name    : integral_sq_le_of_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:23:55.407571+00:00
-- url     : https://prove2.me/theorems/19d483f5-49f8-52bb-97af-98d553b3943c
-- title:
--   integral sq le of close: integral sq le of close
-- statement:
--   `L²` bound for an approximant.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L724-L739
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L724-L739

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

theorem integral_sq_le_of_close {q F : ℂ → ℝ} (hq : MemLp q 2 (volume.restrict (ball (0 : ℂ) 1))) (hF : MemLp F 2 (volume.restrict (ball (0 : ℂ) 1))) {A0 δ : ℝ}
    (hFb : ∫ x in ball (0 : ℂ) 1, F x ^ 2 ≤ A0 ^ 2) (hδ1 : δ ≤ 1) (hδ0 : 0 ≤ δ)
    (hd : ∫ x in ball (0 : ℂ) 1, (q x - F x) ^ 2 ≤ δ ^ 2) :
    ∫ x in ball (0 : ℂ) 1, q x ^ 2 ≤ √(2 * A0 ^ 2 + 2) ^ 2 := by sorry
