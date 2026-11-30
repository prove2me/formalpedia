-- Prove2me | Theorems.hex_26.hex_87.Thm_qform_bdMat
-- name    : qform_bdMat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:58.886136+00:00
-- url     : https://prove2.me/theorems/26877742-5415-4698-b5c7-f340d8b36602
-- title:
--   qform bd Mat: qform bd Mat
-- statement:
--   Expansion of the boundary form of a combination.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2101-L2148
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2101-L2148

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem qform_bdMat {m : ℕ} (h d : Fin m → ℝ → ℂ) (hh : ∀ i, Continuous (h i))
    (hd : ∀ i, Continuous (d i)) (C : ℝ) (c : Fin m → ℂ) :
    qform (bdMat h d C) c =
      -(∫ θ in (0 : ℝ)..(2 * π), conj (∑ i, c i * h i θ) * ∑ j, c j * d j θ).re -
        C * ∫ θ in (0 : ℝ)..(2 * π), ‖∑ i, c i * h i θ‖ ^ 2 := by sorry
