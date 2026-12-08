-- Prove2me | solution 3 for GlobalTheory.AlmostEt.quot_smul_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:36.456565+00:00
-- url     : https://prove2.me/submissions/7668667b-085c-45f1-a524-6b2eb10bb817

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
