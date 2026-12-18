-- Prove2me | Theorems.hex_0b.hex_b5.Thm_P2M_GlobalTheory_MovedDict_negGA_mem_GfC__3c66a652f2a3
-- name    : P2M_GlobalTheory_MovedDict_negGA_mem_GfC__3c66a652f2a3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T03:57:47.770859+00:00
-- url     : https://prove2.me/theorems/0bb5641c-8fff-5f48-ae65-46cf1fdc2fa7
-- title:
--   P2 M Global Theory Moved Dict neg GA mem Gf C  3c66a652f2a3: P2 M Global Theory Moved Dict neg GA mem Gf C  3c66a652f2a3
-- statement:
--   The P2 M Global Theory Moved Dict neg GA mem Gf C  3c66a652f2a3 construction uses the P2 M Global Theory Moved Dict neg GA mem Gf C  3c66a652f2a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualLatticesDifferentiableOperator.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualLatticesDifferentiableOperator.lean#L30-L34

import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_71.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrT
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLatticesEntireIntertwiningStatement
import Definitions.hex_17.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteHeisenbergTranslateSelfDualVacuumFockJetsStatement
import Definitions.hex_13.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticesDifferentiableOperator
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open scoped TensorProduct
open GlobalTheory.MovedDict Formalism.L2.Ker GlobalTheory.SignedHC
noncomputable section
open GlobalTheory GlobalTheory.MovedDict

theorem P2M_GlobalTheory_MovedDict_negGA_mem_GfC__3c66a652f2a3 {D : D7} (V : HSp D) {g : Formalism.L2.Theta.GA D V} (hg : g ∈ GfC V) : negGA V g ∈ GfC (negSp V) := by sorry

alias «GlobalTheory».«MovedDict».«negGA_mem_GfC'» := P2M_GlobalTheory_MovedDict_negGA_mem_GfC__3c66a652f2a3
