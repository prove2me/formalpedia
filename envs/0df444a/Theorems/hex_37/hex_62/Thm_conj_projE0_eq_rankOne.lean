-- Prove2me | Theorems.hex_37.hex_62.Thm_conj_projE0_eq_rankOne
-- name    : conj_projE0_eq_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:54.361137+00:00
-- url     : https://prove2.me/theorems/37628687-10cc-55e4-8f8a-7fd1f59e5f21
-- title:
--   conj proj E0 eq rank One: conj proj E0 eq rank One
-- statement:
--   The conj proj E0 eq rank One construction uses the conj proj E0 eq rank One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L954-L961
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L954-L961

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem conj_projE0_eq_rankOne (M W : L2N →L[ℂ] L2N) :
    M * (star W * projE0 * W) * star M = rankOne (M (star W e0)) := by sorry
