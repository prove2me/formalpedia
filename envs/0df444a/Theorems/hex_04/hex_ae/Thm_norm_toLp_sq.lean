-- Prove2me | Theorems.hex_04.hex_ae.Thm_norm_toLp_sq
-- name    : norm_toLp_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:08:05.053672+00:00
-- url     : https://prove2.me/theorems/04ae0834-8452-580f-9dd7-ed26a0529b00
-- title:
--   norm to Lp sq: norm to Lp sq
-- statement:
--   The norm to Lp sq construction uses the norm to Lp sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6702-L6703
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6702-L6703

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem norm_toLp_sq {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂(volume.restrict (ball (0 : ℂ) 1)) := by sorry
