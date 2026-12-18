-- Prove2me | Theorems.hex_2e.hex_a4.Thm_P2M_GlobalTheory_BotMatch_tmul_ne_zero__217e2cb42e90
-- name    : P2M_GlobalTheory_BotMatch_tmul_ne_zero__217e2cb42e90
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:18:53.901982+00:00
-- url     : https://prove2.me/theorems/2ea46ebd-8816-5534-b46e-62a05939851d
-- title:
--   P2 M Global Theory Bot Match tmul ne zero  217e2cb42e90: P2 M Global Theory Bot Match tmul ne zero  217e2cb42e90
-- statement:
--   The P2 M Global Theory Bot Match tmul ne zero  217e2cb42e90 construction uses the P2 M Global Theory Bot Match tmul ne zero  217e2cb42e90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantTripleCoefficient.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantTripleCoefficient.lean#L58-L67

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_34.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplTupBijective
import Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomExistsIntegrable
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_17.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalMatchingOfHoweDualityStatement
import Definitions.hex_56.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaIntegralsOfMinguezStatement
import Definitions.hex_48.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteBottomDictionaryFramesExponentsKernelStatement
import Definitions.hex_8c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteChainFrameBottomStatement
import Definitions.hex_65.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralFiniteRelationStatement
import Definitions.hex_65.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchingTripleSignatureStatement
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleMatchExistenceStatement
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_02.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainFrameSignatureRelationStatement
import Definitions.hex_e9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareBottomPairsWeightsEqStatement
import Definitions.hex_6c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantTripleCoefficient
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BotMatch

theorem P2M_GlobalTheory_BotMatch_tmul_ne_zero__217e2cb42e90 {Pr Pf : Type} [AddCommGroup Pr] [Module ℂ Pr] [AddCommGroup Pf] [Module ℂ Pf] {x : Pr} {y : Pf}
    (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ℂ] y ≠ 0 := by sorry

alias «GlobalTheory».«BotMatch».«tmul_ne_zero'» := P2M_GlobalTheory_BotMatch_tmul_ne_zero__217e2cb42e90
