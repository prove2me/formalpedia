-- Prove2me | Theorems.hex_06.hex_06.Thm_GlobalTheory_DedekindCodimG_finrank_quot_mul
-- name    : GlobalTheory.DedekindCodimG.finrank_quot_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:17.77367+00:00
-- url     : https://prove2.me/theorems/06063e27-99f5-48de-8c27-eba2496b6f1f
-- title:
--   Dedekind Codim G: finrank quot mul
-- statement:
--   The Dedekind Codim G construction uses the finrank quot mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean#L146-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean#L146-L153

import Mathlib
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodimG
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem GlobalTheory.DedekindCodimG.finrank_quot_mul (I J : Ideal A) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    Module.finrank k (A ⧸ (I * J)) = Module.finrank k (A ⧸ I) + Module.finrank k (A ⧸ J) := by sorry
