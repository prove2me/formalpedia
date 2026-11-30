-- Prove2me | Theorems.hex_42.hex_b4.Thm_holW_scale
-- name    : holW_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:49:22.837134+00:00
-- url     : https://prove2.me/theorems/42b4f09c-741a-514d-b326-69d956c7fd5d
-- title:
--   hol W scale: hol W scale
-- statement:
--   The hol W scale construction uses the hol W scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3526-L3527
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3526-L3527

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)

theorem holW_scale (s r : ℝ) : holW (fun z => G ((s : ℂ) * z)) k r = holW G k (s * r) := by sorry
