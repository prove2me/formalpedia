-- Prove2me | Theorems.hex_1d.hex_74.Thm_hasDerivAt_logHoloC
-- name    : hasDerivAt_logHoloC
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:40:55.336666+00:00
-- url     : https://prove2.me/theorems/1d74e788-6281-5035-a244-5640132f396b
-- title:
--   has Deriv At log Holo C: has Deriv At log Holo C
-- statement:
--   The has Deriv At log Holo C construction uses the has Deriv At log Holo C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5637-L5682
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5637-L5682

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}

theorem hasDerivAt_logHoloC (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w₀ : ℂ} (hw₀ : w₀ ∈ ball c r) :
    HasDerivAt (logHoloC G a c)
      (∫ η, (G η : ℂ) * ((1 + (w₀ - c) * a η)⁻¹ * a η)) w₀ := by sorry
