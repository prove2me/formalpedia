-- Prove2me | Theorems.hex_40.hex_ff.Thm_reflPot_eq_logHolo
-- name    : reflPot_eq_logHolo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:41:42.508998+00:00
-- url     : https://prove2.me/theorems/40ffda86-604a-542e-9697-21032e8fa4df
-- title:
--   refl Pot eq log Holo: refl Pot eq log Holo
-- statement:
--   The refl Pot eq log Holo construction uses the refl Pot eq log Holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6139-L6146
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6139-L6146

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

theorem reflPot_eq_logHolo (hf : BddSupp F M ρ) : reflPot F = logHolo F (reflA ρ) 0 := by sorry
