-- Prove2me | solution 3 for GlobalTheory.VanishNonEll.prodMap_id_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:59:32.521827+00:00
-- url     : https://prove2.me/submissions/2e1566f5-f0e4-4651-8d51-63d98b722c1c

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
import Definitions.hex_21.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDvdPowOfAevalEqZero
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCharpolyNotSeparable
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCusp
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.VanishNonEll
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd
variable {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [IsTopologicalGroup G₁] [IsTopologicalGroup G₂]
theorem solution : (MonoidHom.id G₁).prodMap (MonoidHom.id G₂) = MonoidHom.id (G₁ × G₂) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold MonoidHom.id; try unfold prodMap; first | rfl | ring | abel | norm_num | simp_all | grind)
