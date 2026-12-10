-- Prove2me | Theorems.hex_31.hex_d0.Thm_MIPRE_IsRE_drop
-- name    : MIPRE.IsRE.drop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T17:44:20.724401+00:00
-- url     : https://prove2.me/theorems/31d0c0df-11e4-583c-a0e5-86711808cdd9
-- title:
--   Lemma `MIPRE.IsRE.drop`
-- statement:
--   Computability lemma for `MIPRE.IsRE`: `MIPRE.IsRE.drop`.
--
--   IsRE {z | z.drop n ∈ L}
-- source:
--   arXiv:2609.39318 -- computability infrastructure for IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.IsRE.drop {L : Set BitStr} (hL : IsRE L) (n : ℕ) : IsRE {z | z.drop n ∈ L} := by sorry
