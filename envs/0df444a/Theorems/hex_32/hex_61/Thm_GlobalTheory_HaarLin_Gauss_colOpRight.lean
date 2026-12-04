-- Prove2me | Theorems.hex_32.hex_61.Thm_GlobalTheory_HaarLin_Gauss_colOpRight
-- name    : GlobalTheory.HaarLin.Gauss.colOpRight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:38:40.374735+00:00
-- url     : https://prove2.me/theorems/32612236-bebc-5210-91c9-8421301ce191
-- title:
--   Gauss: col Op Right
-- statement:
--   The Gauss construction uses the col Op Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableRangeOneDetUnitElementary.lean#L79-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StableRangeOneDetUnitElementary.lean#L79-L93

import Mathlib
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulVecOfMemTD
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableRangeOneDetUnitElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HaarLin
open GlobalTheory GlobalTheory.HaarLin GlobalTheory.HaarLin.Gauss
open Matrix
variable {R : Type} [CommRing R]

theorem GlobalTheory.HaarLin.Gauss.colOpRight {κ : Type} [Fintype κ] [DecidableEq κ] (p : κ) (w : κ → R) (s : Finset κ) (hs : p ∉ s) :
    ∃ E ∈ TD R κ, ∀ (M : Matrix κ κ R) a b, (M * E) a b = M a b + if b ∈ s then w b * M a p else 0 := by sorry
