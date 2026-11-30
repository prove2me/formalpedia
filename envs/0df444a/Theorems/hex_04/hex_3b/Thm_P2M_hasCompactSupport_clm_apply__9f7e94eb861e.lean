-- Prove2me | Theorems.hex_04.hex_3b.Thm_P2M_hasCompactSupport_clm_apply__9f7e94eb861e
-- name    : P2M_hasCompactSupport_clm_apply__9f7e94eb861e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:36.281435+00:00
-- url     : https://prove2.me/theorems/043bfebe-fb89-5dbc-9737-d3cde29b1088
-- title:
--   P2 M has Compact Support clm apply  9f7e94eb861e: P2 M has Compact Support clm apply  9f7e94eb861e
-- statement:
--   The P2 M has Compact Support clm apply  9f7e94eb861e construction uses the P2 M has Compact Support clm apply  9f7e94eb861e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3615-L3617
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3615-L3617

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem P2M_hasCompactSupport_clm_apply__9f7e94eb861e {L : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ} (h : HasCompactSupport L)
    (v w : ℂ) : HasCompactSupport fun x => L x v w := by sorry

alias «hasCompactSupport_clm_apply₂» := P2M_hasCompactSupport_clm_apply__9f7e94eb861e
