-- Prove2me | solution 2 for GlobalTheory.MixModel.OrthDec.mem_ratL_resT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:46:43.882071+00:00
-- url     : https://prove2.me/submissions/7faa45f8-b55b-427d-8c30-5373305b9ae1

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel
variable {D : D7}
open GlobalTheory.MixModel.OrthDec
variable {T A B : HSp D} (d : OrthDec T A B)
namespace GlobalTheory.MixModel.OrthDec
theorem _root_.solution (S : HSp D) (x : WO S T) :
    x ∈ ratL T S ↔ (d.resT S x).1 ∈ ratL A S ∧ (d.resT S x).2 ∈ ratL B S := by
  refine ⟨fun h => ⟨ratMx_mul (rat_mem _) h, ratMx_mul (rat_mem _) h⟩, fun h => ?_⟩
  rw [← (d.resT S).symm_apply_apply x]
  exact add_mem (ratMx_mul (rat_mem _) h.1) (ratMx_mul (rat_mem _) h.2)
end GlobalTheory.MixModel.OrthDec
