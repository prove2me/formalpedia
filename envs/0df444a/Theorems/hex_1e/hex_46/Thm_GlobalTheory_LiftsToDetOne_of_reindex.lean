-- Prove2me | Theorems.hex_1e.hex_46.Thm_GlobalTheory_LiftsToDetOne_of_reindex
-- name    : GlobalTheory.LiftsToDetOne.of_reindex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T18:05:21.557926+00:00
-- url     : https://prove2.me/theorems/1e46ce2b-53cb-40f1-9bd9-f96844c0167f
-- title:
--   Lifts To Det One: of reindex
-- statement:
--   The Lifts To Det One construction uses the of reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsSymplecticBasisToMatrixOffDiagDvd.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsSymplecticBasisToMatrixOffDiagDvd.lean#L67-L72

import Mathlib
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module Function
open private exists_symmetric_X_invertible_add_mul_of_ker_inter_eq_bot from
  Mathlib.LinearAlgebra.SymplecticGroup
open GlobalTheory
variable {S R : Type*} [CommRing S] [CommRing R] {f : S →+* R}
  {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
open GlobalTheory.LiftsToDetOne

theorem GlobalTheory.LiftsToDetOne.of_reindex {A : Matrix n n R} (e : n ≃ m) (h : LiftsToDetOne f (reindex e e A)) :
    LiftsToDetOne f A := by sorry
