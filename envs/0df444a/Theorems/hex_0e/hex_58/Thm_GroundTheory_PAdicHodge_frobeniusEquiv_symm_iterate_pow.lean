-- Prove2me | Theorems.hex_0e.hex_58.Thm_GroundTheory_PAdicHodge_frobeniusEquiv_symm_iterate_pow
-- name    : GroundTheory.PAdicHodge.frobeniusEquiv_symm_iterate_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:12:08.668797+00:00
-- url     : https://prove2.me/theorems/0e581e1c-4f63-4e4e-8c68-9b3ad4bbd9da
-- title:
--   PAdic Hodge: frobenius Equiv symm iterate pow
-- statement:
--   The PAdic Hodge construction uses the frobenius Equiv symm iterate pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L334-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaCohen.lean#L334-L340

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
omit [CompleteSpace K] [IsDiscreteValuationRing (normInteger K)] [CharZero K]

theorem GroundTheory.PAdicHodge.frobeniusEquiv_symm_iterate_pow {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
    (a : R) (n : ℕ) : ((frobeniusEquiv R p).symm^[n] a) ^ p ^ n = a := by sorry
