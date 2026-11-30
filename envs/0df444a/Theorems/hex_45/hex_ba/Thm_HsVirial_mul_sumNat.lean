-- Prove2me | Theorems.hex_45.hex_ba.Thm_HsVirial_mul_sumNat
-- name    : HsVirial.mul_sumNat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:42.374496+00:00
-- url     : https://prove2.me/theorems/45ba4f36-67c2-58bb-8793-b9890704b23e
-- title:
--   Hs Virial: mul sum Nat
-- statement:
--   The Hs Virial construction uses the mul sum Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L69-L74
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L69-L74

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.mul_sumNat {xs : List Nat} (a : Nat) :
    a * sumNat xs = sumNat (xs.map (fun b => a * b)) := by sorry
