-- Prove2me | Theorems.hex_36.hex_5b.Thm_GlobalTheory_T_kummerRelation_boundary_kernel_generator_sum_zero
-- name    : GlobalTheory.T.kummerRelation_boundary_kernel_generator_sum_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:04:43.156938+00:00
-- url     : https://prove2.me/theorems/365b2a3b-543c-5c58-8a8e-a5219861fa75
-- title:
--   T: kummer Relation boundary kernel generator sum zero
-- statement:
--   The T construction uses the kummer Relation boundary kernel generator sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerRelationBoundaryKernelGeneratorSumZeroStatement.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerRelationBoundaryKernelGeneratorSumZeroStatement.lean#L12-L16

import Mathlib
import Definitions.hex_9f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerRelationBoundaryKernelGeneratorSumZero
import Mathlib
import Definitions.hex_f7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecEqZeroOfLoc
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_26.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafSectionLocallyFiniteCombinationStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_6c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerRelationBoundaryKernelGeneratorSumZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KummerSplit
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kummerRelation_boundary_kernel_generator_sum_zero : ∀ (q : ℕ) [NeZero q] (V : Scheme.{0}) (c : (tripP q).obj (op V) →₀ ULift.{1} (ZMod q)), (c.sum fun x r => r • (freeGen (ZMod q) unitsP V (unitsP.mk (tripP.get x).tgt) - freeGen (ZMod q) unitsP V (unitsP.mk (tripP.get x).src))) = 0 → (c.sum fun x r => r • resGen 1 (tripP.get x).root) = 0 := by sorry
