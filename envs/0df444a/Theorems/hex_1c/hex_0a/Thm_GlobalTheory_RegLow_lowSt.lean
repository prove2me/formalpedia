-- Prove2me | Theorems.hex_1c.hex_0a.Thm_GlobalTheory_RegLow_lowSt
-- name    : GlobalTheory.RegLow.lowSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:58:57.599208+00:00
-- url     : https://prove2.me/theorems/1c0ae621-6156-5987-83f2-1e9abcdb7b5c
-- title:
--   Reg Low: low St
-- statement:
--   The Reg Low construction uses the low St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowStatementOfConstants.lean#L66-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowStatementOfConstants.lean#L66-L139

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightGreenVanishesOffBoundaryStatement
import Definitions.hex_44.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightGreenContinuousOffBoundaryStatement
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerExponentialChartLimitStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricCutoffIntegrableStatement
import Definitions.hex_45.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowStatementOfConstants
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
open GlobalTheory GlobalTheory.RegLow

theorem GlobalTheory.RegLow.lowSt : Hypotheses2 → HypothesesH → KernelSt → SizeSt → ConstSt → LowSt := by sorry
