-- Prove2me | solution 2 for GlobalTheory.AlmostEt.quot_smul_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:31.090375+00:00
-- url     : https://prove2.me/submissions/d7bb65db-c817-4937-a371-77a242f6d11e

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_55.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityMovesIntegersOfNeOneStatement
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleOfMovesIntegersStatement
import Definitions.hex_64.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlmostPurityOfNormalFiniteIndexSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
theorem solution {L : Type} [Field L] {G : Type} [Group G]
    [MulSemiringAction G L] (U : Subgroup G) [U.Normal] (g : G) (x : Fix L U) :
    (((g : G ⧸ U) • x : Fix L U) : L) = g • (x : L) := by 
  rfl
