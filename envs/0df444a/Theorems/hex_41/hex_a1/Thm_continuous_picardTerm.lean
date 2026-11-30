-- Prove2me | Theorems.hex_41.hex_a1.Thm_continuous_picardTerm
-- name    : continuous_picardTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:43:57.308136+00:00
-- url     : https://prove2.me/theorems/41a13b9c-b43c-54ef-b0a7-702a798caf60
-- title:
--   continuous picard Term: continuous picard Term
-- statement:
--   The continuous picard Term construction uses the continuous picard Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L447-L453
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L447-L453

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem continuous_picardTerm {C : ℝ → 𝔸} (hC : Continuous C) (n : ℕ) :
    Continuous (picardTerm C n) := by sorry
