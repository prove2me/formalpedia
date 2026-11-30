-- Prove2me | Theorems.hex_36.hex_bf.Thm_HsVirial_sumInt_perm
-- name    : HsVirial.sumInt_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:28.155491+00:00
-- url     : https://prove2.me/theorems/36bf3b2f-04db-4820-9213-5d02bd22c0ca
-- title:
--   Hs Virial: sum Int perm
-- statement:
--   The Hs Virial construction uses the sum Int perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L275-L284
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L275-L284

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumInt_perm {as bs : List Int} (h : as.Perm bs) :
    sumInt as = sumInt bs := by sorry
