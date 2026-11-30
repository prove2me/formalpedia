-- Prove2me | Theorems.hex_47.hex_81.Thm_CurrentFormAddF
-- name    : CurrentFormAddF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:52:57.166501+00:00
-- url     : https://prove2.me/theorems/47818f8b-5efe-4d5b-b201-e6112289a223
-- title:
--   Current Form Add F: Current Form Add F
-- statement:
--   `curveCurrent γ ·` is additive in the `f` slot of a `1`-form, holding `π` fixed
--   (paper.tex 1400, "use multilinearity").
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CurrentFormAddF.lean#L9-L28
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CurrentFormAddF.lean#L9-L28

import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_8d.hex_a1.Def_Tablet_CurveLipschitz
import Definitions.hex_7b.hex_00.Def_Tablet_CurrentFormAddF
import Theorems.hex_5e.hex_c0.Thm_CurveLipschitz

set_option autoImplicit false
open MeasureTheory

theorem CurrentFormAddF {E : Type*} [MetricSpace E] (γ : Curve E) (ω1 ω2 ω12 : Form1 E)
    (hpi1 : ω1.pi = ω12.pi) (hpi2 : ω2.pi = ω12.pi)
    (hf : ∀ x, ω12.f x = ω1.f x + ω2.f x) :
    curveCurrent γ ω12 = curveCurrent γ ω1 + curveCurrent γ ω2 := by sorry
