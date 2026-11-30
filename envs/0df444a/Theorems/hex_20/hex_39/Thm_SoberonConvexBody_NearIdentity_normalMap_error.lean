-- Prove2me | Theorems.hex_20.hex_39.Thm_SoberonConvexBody_NearIdentity_normalMap_error
-- name    : SoberonConvexBody.NearIdentity.normalMap_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:13:03.185914+00:00
-- url     : https://prove2.me/theorems/20394660-9242-5e55-b609-73f3ce75aaca
-- title:
--   Near Identity: normal Map error
-- statement:
--   The Near Identity construction uses the normal Map error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L46-L63
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/NearIdentity.lean#L46-L63

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity

theorem SoberonConvexBody.NearIdentity.normalMap_error {q : Fin 4 -> E4} (hq : IsONFrame q)
    (n : Fin 4 -> E4) (d : Real) (hd : 0 ≤ d)
    (h : forall i, norm (n i-q i) ≤ d) (x : E4) :
    norm (normalMap hq n x-x) ≤ 4*d*norm x := by sorry
