-- Prove2me | Theorems.hex_48.hex_06.Thm_GlobalTheory_PicDiv_SquarefreeFibre_algebraMap_norm_mem_span
-- name    : GlobalTheory.PicDiv.SquarefreeFibre.algebraMap_norm_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:57:58.22715+00:00
-- url     : https://prove2.me/theorems/4806426c-a76f-56a7-817b-b1e61842cf2a
-- title:
--   Squarefree Fibre: algebra Map norm mem span
-- statement:
--   The Squarefree Fibre construction uses the algebra Map norm mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapNormMemSpan.lean#L7-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapNormMemSpan.lean#L7-L22

import Mathlib
import Definitions.hex_61.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapNormMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.PicDiv GlobalTheory.PicDiv.SquarefreeFibre

theorem GlobalTheory.PicDiv.SquarefreeFibre.algebraMap_norm_mem_span {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Free R S] [Module.Finite R S] (g : S) :
    algebraMap R S (Algebra.norm R g) ∈ Ideal.span {g} := by sorry
