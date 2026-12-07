-- Prove2me | solution 1 for GlobalTheory.FunObj.StdDatum.PhaseCong.alg1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:14:58.556571+00:00
-- url     : https://prove2.me/submissions/e12a1620-605e-4da8-b804-ac7f1a45fca4

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_2a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PtHomInjective
import Definitions.hex_3e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewIdealLatticeIsSelfDualStatement
import Definitions.hex_91.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCongruentOfCommutatorPhaseEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise nonZeroDivisors
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.StdDatum GlobalTheory.FunObj.StdDatum.PhaseCong
variable {D : D7}
namespace GlobalTheory.FunObj.StdDatum.PhaseCong
theorem _root_.solution {G : Type*} [AddCommGroup G] (p q u v : G) : p - q = (v - q) - (u - p) + (u - v) := by abel
end GlobalTheory.FunObj.StdDatum.PhaseCong
