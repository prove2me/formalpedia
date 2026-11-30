-- Prove2me | Theorems.hex_12.hex_c8.Thm_strictMonoOn_of_rderiv_pos
-- name    : strictMonoOn_of_rderiv_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:23:34.017328+00:00
-- url     : https://prove2.me/theorems/12c8d31d-5622-42c9-a8be-8a607e2087b2
-- title:
--   strict Mono On of rderiv pos: strict Mono On of rderiv pos
-- statement:
--   The strict Mono On of rderiv pos construction uses the strict Mono On of rderiv pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4787-L4807
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4787-L4807

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex

theorem strictMonoOn_of_rderiv_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hnn : ∀ x ∈ Ico a b, 0 ≤ f' x) (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) := by sorry
