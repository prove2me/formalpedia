-- Prove2me | Theorems.hex_13.hex_69.Thm_BernsteinSzego
-- name    : BernsteinSzego
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T00:44:45.523929+00:00
-- url     : https://prove2.me/theorems/1369259e-c587-433c-8648-e73788a800f8
-- title:
--   Bernstein Szego: Bernstein Szego
-- statement:
--   The Bernstein-Szego inequality: a real trigonometric polynomial `T` of
--   degree at most `m ≥ 1` with `‖T‖_∞ ≤ 1` satisfies `T^2 + (T')^2/m^2 ≤ 1`.
--
--   Source: https://github.com/na0b/pharmonicpoly-lean/blob/df7300b4503a05e91ccf27d17867a227b263850b/PHarmonicPoly/BernsteinSzego.lean#L13-L242
-- source:
--   https://github.com/na0b/pharmonicpoly-lean/blob/df7300b4503a05e91ccf27d17867a227b263850b/PHarmonicPoly/BernsteinSzego.lean#L13-L242

module
public import Definitions.hex_88.hex_ad.Def_PHarmonicPoly_TrigPolyZeroCount
public import Definitions.hex_ea.hex_de.Def_PHarmonicPoly_TrigPolyLinComb
public import Definitions.hex_73.hex_f8.Def_PHarmonicPoly_TrigPolySmooth
public import Definitions.hex_89.hex_9f.Def_PHarmonicPoly_InteriorZeroOfSignChange
public import Definitions.hex_80.hex_62.Def_PHarmonicPoly_AngleOfUnitCirclePoint
public import Definitions.hex_3b.hex_8c.Def_PHarmonicPoly_BernsteinSzego
public import Theorems.hex_28.hex_6d.Thm_AngleOfUnitCirclePoint
public import Theorems.hex_7a.hex_a5.Thm_InteriorZeroOfSignChange
public import Theorems.hex_0d.hex_ce.Thm_TrigPolyLinComb
public import Theorems.hex_9e.hex_b8.Thm_TrigPolySmooth
public import Theorems.hex_46.hex_9c.Thm_TrigPolyZeroCount

set_option autoImplicit false
@[expose] public section
public section

theorem BernsteinSzego {m : ℕ} (hm : 1 ≤ m) {T : ℝ → ℝ} (hT : TrigPolyLe m T)
    (hbd : ∀ t : ℝ, |T t| ≤ 1) :
    ∀ t : ℝ, (T t) ^ 2 + (deriv T t) ^ 2 / (m : ℝ) ^ 2 ≤ 1 := by sorry
