-- Prove2me | Theorems.hex_1c.hex_55.Thm_HsVirial_sumNat_append
-- name    : HsVirial.sumNat_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:29.90945+00:00
-- url     : https://prove2.me/theorems/1c550340-23c7-5c7c-898e-69228b9a0a86
-- title:
--   Hs Virial: sum Nat append
-- statement:
--   The Hs Virial construction uses the sum Nat append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L31-L36
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L31-L36

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumNat_append {as bs : List Nat} :
    sumNat (as ++ bs) = sumNat as + sumNat bs := by sorry
