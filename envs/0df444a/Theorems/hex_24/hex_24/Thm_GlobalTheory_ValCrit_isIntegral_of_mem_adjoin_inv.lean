-- Prove2me | Theorems.hex_24.hex_24.Thm_GlobalTheory_ValCrit_isIntegral_of_mem_adjoin_inv
-- name    : GlobalTheory.ValCrit.isIntegral_of_mem_adjoin_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:14:29.923528+00:00
-- url     : https://prove2.me/theorems/2424a05f-6f58-573f-b612-bb2c7f45146d
-- title:
--   Val Crit: is Integral of mem adjoin inv
-- statement:
--   The Val Crit construction uses the is Integral of mem adjoin inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfMemAdjoinInv.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfMemAdjoinInv.lean#L10-L30

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_a1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfMemAdjoinInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ValCrit
open Polynomial

theorem GlobalTheory.ValCrit.isIntegral_of_mem_adjoin_inv {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (y : K) (hy : y ≠ 0)
    (h : y⁻¹ ∈ Algebra.adjoin R {y}) : IsIntegral R y⁻¹ := by sorry
