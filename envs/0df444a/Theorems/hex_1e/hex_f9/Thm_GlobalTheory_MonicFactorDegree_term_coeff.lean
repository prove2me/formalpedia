-- Prove2me | Theorems.hex_1e.hex_f9.Thm_GlobalTheory_MonicFactorDegree_term_coeff
-- name    : GlobalTheory.MonicFactorDegree.term_coeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:40:30.354671+00:00
-- url     : https://prove2.me/theorems/1ef9d56f-ca2d-4b5d-b1fb-efccc68928e1
-- title:
--   Monic Factor Degree: term coeff
-- statement:
--   The Monic Factor Degree construction uses the term coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MonicFactorCoeffNatDegreeLe.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MonicFactorCoeffNatDegreeLe.lean#L12-L20

import Mathlib
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonicFactorCoeffNatDegreeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.MonicFactorDegree
variable {κ : Type} [Field κ]

theorem GlobalTheory.MonicFactorDegree.term_coeff (D j m i : ℕ) (p : Polynomial κ) :
    (((mapRingHom (C : κ →+* Polynomial κ)) p * (C X * X ^ D) ^ j).coeff m).coeff i =
      if D * j ≤ m then (if i = j then p.coeff (m - D * j) else 0) else 0 := by sorry
