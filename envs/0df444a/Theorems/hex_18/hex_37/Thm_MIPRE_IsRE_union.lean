-- Prove2me | Theorems.hex_18.hex_37.Thm_MIPRE_IsRE_union
-- name    : MIPRE.IsRE.union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T15:15:55.66007+00:00
-- url     : https://prove2.me/theorems/1837ab1e-af55-5246-85cb-d88c518ece87
-- title:
--   Lemma `MIPRE.IsRE.union`
-- statement:
--   The Lean lemma `MIPRE.IsRE.union`, computability infrastructure for the mission on unital noise (arXiv:2609.39318).
--
--   IsRE (L ∪ K)
-- source:
--   arXiv:2609.39318 -- computability infrastructure for the class IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.IsRE.union {L K : Set BitStr} (hL : IsRE L) (hK : IsRE K) : IsRE (L ∪ K) := by sorry
