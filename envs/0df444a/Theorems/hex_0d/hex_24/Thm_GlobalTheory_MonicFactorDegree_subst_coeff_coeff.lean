-- Prove2me | Theorems.hex_0d.hex_24.Thm_GlobalTheory_MonicFactorDegree_subst_coeff_coeff
-- name    : GlobalTheory.MonicFactorDegree.subst_coeff_coeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:40:17.448801+00:00
-- url     : https://prove2.me/theorems/0d24a9d4-8454-4752-b004-4e2b8e10e78e
-- title:
--   Monic Factor Degree: subst coeff coeff
-- statement:
--   The Monic Factor Degree construction uses the subst coeff coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MonicFactorCoeffNatDegreeLe.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MonicFactorCoeffNatDegreeLe.lean#L22-L28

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

theorem GlobalTheory.MonicFactorDegree.subst_coeff_coeff (D : ℕ) (P : Polynomial (Polynomial κ)) (i k : ℕ) :
    ((subst D P).coeff (k + D * i)).coeff i = (P.coeff i).coeff k := by sorry
