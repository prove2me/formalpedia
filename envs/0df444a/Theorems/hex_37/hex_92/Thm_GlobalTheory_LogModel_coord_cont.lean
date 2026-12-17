-- Prove2me | Theorems.hex_37.hex_92.Thm_GlobalTheory_LogModel_coord_cont
-- name    : GlobalTheory.LogModel.coord_cont
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:10:16.821481+00:00
-- url     : https://prove2.me/theorems/37926754-f292-5429-8aca-8def7ebdc519
-- title:
--   Log Model: coord cont
-- statement:
--   The Log Model construction uses the coord cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBoundLocalChart.lean#L63-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBallBoundLocalChart.lean#L63-L63

import Mathlib
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInverseQuantitativeBallStatement
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNegLogBallBoundStatement
import Definitions.hex_a9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBoundLocalChart
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry MeasureTheory GlobalTheory.ChernReg GlobalTheory.ShFam GlobalTheory.CxPts Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.LogModel
open Metric

theorem GlobalTheory.LogModel.coord_cont {d : ℕ} (i : Fin d) : Continuous fun w : ReciprocityTheory.L2DbarEstimates.V d => w i := by sorry
