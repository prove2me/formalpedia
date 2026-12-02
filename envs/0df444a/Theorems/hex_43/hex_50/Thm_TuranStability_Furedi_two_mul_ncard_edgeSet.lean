-- Prove2me | Theorems.hex_43.hex_50.Thm_TuranStability_Furedi_two_mul_ncard_edgeSet
-- name    : TuranStability.Furedi.two_mul_ncard_edgeSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:46:38.873538+00:00
-- url     : https://prove2.me/theorems/435088ad-199c-5247-b7fa-30ef847859bc
-- title:
--   Furedi: two mul ncard edge Set
-- statement:
--   The Furedi construction uses the two mul ncard edge Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L162-L167
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L162-L167

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem TuranStability.Furedi.two_mul_ncard_edgeSet {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    2 * H.edgeSet.ncard = ∑ u, ∑ v, if H.Adj u v then 1 else 0 := by sorry

alias «Furedi».«two_mul_ncard_edgeSet» := TuranStability.Furedi.two_mul_ncard_edgeSet
