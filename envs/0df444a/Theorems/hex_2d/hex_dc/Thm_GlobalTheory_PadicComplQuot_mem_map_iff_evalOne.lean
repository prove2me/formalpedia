-- Prove2me | Theorems.hex_2d.hex_dc.Thm_GlobalTheory_PadicComplQuot_mem_map_iff_evalOne
-- name    : GlobalTheory.PadicComplQuot.mem_map_iff_evalOne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:46:22.15704+00:00
-- url     : https://prove2.me/theorems/2ddc6248-9146-5eec-b874-6e8c92a952a5
-- title:
--   Padic Compl Quot: mem map iff eval One
-- statement:
--   The Padic Compl Quot construction uses the mem map iff eval One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionQuotientKerEq.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionQuotientKerEq.lean#L8-L11

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_e2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEq
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
open GlobalTheory GlobalTheory.PadicComplQuot

theorem GlobalTheory.PadicComplQuot.mem_map_iff_evalOne {A : Type} [CommRing A] (I : Ideal A) (hI : I.FG) (x : AdicCompletion I A) :
    x ∈ I.map (algebraMap A (AdicCompletion I A)) ↔ AdicCompletion.evalOneₐ I x = 0 := by sorry
