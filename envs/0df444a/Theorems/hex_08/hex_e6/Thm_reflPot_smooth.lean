-- Prove2me | Theorems.hex_08.hex_e6.Thm_reflPot_smooth
-- name    : reflPot_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:16:17.685923+00:00
-- url     : https://prove2.me/theorems/08e6ee41-2722-403f-bcae-118c50960cb6
-- title:
--   refl Pot smooth: refl Pot smooth
-- statement:
--   The refl Pot smooth construction uses the refl Pot smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6148-L6165
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6148-L6165

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}

theorem reflPot_smooth (hf : BddSupp F M ρ) (hρ0 : 0 ≤ ρ) {w : ℂ} (hw : ρ * ‖w‖ < 1)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (reflPot F) w ∧ Laplacian.laplacian (reflPot F) w = 0 := by sorry
