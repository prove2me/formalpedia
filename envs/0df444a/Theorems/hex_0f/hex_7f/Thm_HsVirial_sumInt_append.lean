-- Prove2me | Theorems.hex_0f.hex_7f.Thm_HsVirial_sumInt_append
-- name    : HsVirial.sumInt_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:57.152663+00:00
-- url     : https://prove2.me/theorems/0f7fc203-2b7e-5da2-a807-44594e96c2d0
-- title:
--   Hs Virial: sum Int append
-- statement:
--   The Hs Virial construction uses the sum Int append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L238-L243
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L238-L243

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumInt_append {as bs : List Int} :
    sumInt (as ++ bs) = sumInt as + sumInt bs := by sorry
