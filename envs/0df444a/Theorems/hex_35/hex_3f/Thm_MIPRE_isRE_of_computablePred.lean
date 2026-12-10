-- Prove2me | Theorems.hex_35.hex_3f.Thm_MIPRE_isRE_of_computablePred
-- name    : MIPRE.isRE_of_computablePred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-10T13:50:54.987672+00:00
-- url     : https://prove2.me/theorems/353f9006-70bc-5711-a268-26934c755e56
-- title:
--   Lemma `MIPRE.isRE_of_computablePred`
-- statement:
--   The Lean lemma `MIPRE.isRE_of_computablePred`, computability infrastructure for the mission on unital noise (arXiv:2609.39318).
--
--   IsRE L
-- source:
--   arXiv:2609.39318 -- computability infrastructure for the class IsRE.

import Mathlib
import Definitions.hex_8d.hex_7c.Def_MIPRE_Foundations_ClassMIPStarComputable

open MIPRE MIPRE.Cost

theorem MIPRE.isRE_of_computablePred {L : Set BitStr} (h : ComputablePred (· ∈ L)) : IsRE L := by sorry
