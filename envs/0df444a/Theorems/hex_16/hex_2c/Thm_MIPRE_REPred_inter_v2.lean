-- Prove2me | Theorems.hex_16.hex_2c.Thm_MIPRE_REPred_inter_v2
-- name    : MIPRE.REPred.inter_v2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T17:32:30.988263+00:00
-- url     : https://prove2.me/theorems/162c7db1-3ee0-51b1-bd3a-e20bd47f3a63
-- title:
--   Lemma `MIPRE.REPred.inter_v2`
-- statement:
--   Computability lemma for `MIPRE.IsRE`: `MIPRE.REPred.inter`.
--
--   REPred fun a => p a ∧ q a
-- source:
--   arXiv:2609.39318 -- computability infrastructure for IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.REPred.inter_v2 {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∧ q a := by sorry
