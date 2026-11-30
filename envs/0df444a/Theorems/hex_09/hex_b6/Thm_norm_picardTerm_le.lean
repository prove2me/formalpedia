-- Prove2me | Theorems.hex_09.hex_b6.Thm_norm_picardTerm_le
-- name    : norm_picardTerm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:44:02.601146+00:00
-- url     : https://prove2.me/theorems/09b696d2-304a-5b11-8d2f-7f01bdbb8351
-- title:
--   norm picard Term le: norm picard Term le
-- statement:
--   The norm picard Term le construction uses the norm picard Term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L485-L507
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L485-L507

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem norm_picardTerm_le {C : ℝ → 𝔸} {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M)
    (n : ℕ) (t : ℝ) :
    ‖picardTerm C n t‖ ≤ ‖(1 : 𝔸)‖ * (M * |t|) ^ n / n.factorial := by sorry
