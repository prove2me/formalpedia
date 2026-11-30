-- Prove2me | Theorems.hex_16.hex_48.Thm_GlobalTheory_ChowHt_Associativity_localLength_ne_top_of_le
-- name    : GlobalTheory.ChowHt.Associativity.localLength_ne_top_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:51.851825+00:00
-- url     : https://prove2.me/theorems/16482b7a-a242-4043-b551-c2ccc2f60b41
-- title:
--   Associativity: local Length ne top of le
-- statement:
--   The Associativity construction uses the local Length ne top of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDegreeEqSumOverComponents.lean#L131-L136

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {R : Type} [CommRing R]

theorem GlobalTheory.ChowHt.Associativity.localLength_ne_top_of_le [IsNoetherianRing R] {J I Q : Ideal R} [Q.IsPrime]
    (hQ : Q ∈ J.minimalPrimes) (hJ : J ≤ I) : localLength I Q ≠ ⊤ := by sorry
