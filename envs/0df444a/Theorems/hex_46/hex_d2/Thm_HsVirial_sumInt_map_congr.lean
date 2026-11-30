-- Prove2me | Theorems.hex_46.hex_d2.Thm_HsVirial_sumInt_map_congr
-- name    : HsVirial.sumInt_map_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:07.084681+00:00
-- url     : https://prove2.me/theorems/46d2d0ce-f41c-5688-ba3a-cca29234a93c
-- title:
--   Hs Virial: sum Int map congr
-- statement:
--   The Hs Virial construction uses the sum Int map congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L245-L251
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L245-L251

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumInt_map_congr {A : Type} {xs : List A} {f g : A -> Int}
    (h : forall a, f a = g a) :
    sumInt (xs.map f) = sumInt (xs.map g) := by sorry
