-- Prove2me | Theorems.hex_42.hex_c8.Thm_GlobalTheory_GradFlag_gradSt
-- name    : GlobalTheory.GradFlag.gradSt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:36:00.844493+00:00
-- url     : https://prove2.me/theorems/42c8443a-35ea-59a2-86fb-3b1a919964bf
-- title:
--   Grad Flag: grad St
-- statement:
--   The Grad Flag construction uses the grad St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradientStatement.lean#L188-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradientStatement.lean#L188-L188

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_3c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricRatioDifferentiableChartStatement
import Definitions.hex_58.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricRatioDifferentiableNonnegStatement
import Definitions.hex_6b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open CategoryTheory AlgebraicGeometry GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
open GlobalTheory.ChartGlue Topology Filter
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradFlag

theorem GlobalTheory.GradFlag.gradSt : Hypotheses2 → HypothesesH → GradSt := by sorry
