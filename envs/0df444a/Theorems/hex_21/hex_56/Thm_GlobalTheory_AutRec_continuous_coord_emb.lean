-- Prove2me | Theorems.hex_21.hex_56.Thm_GlobalTheory_AutRec_continuous_coord_emb
-- name    : GlobalTheory.AutRec.continuous_coord_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:54:24.629031+00:00
-- url     : https://prove2.me/theorems/2156dbd4-f89c-5d35-b926-27954f59a153
-- title:
--   Aut Rec: continuous coord emb
-- statement:
--   The Aut Rec construction uses the continuous coord emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAutRepOfVecFun.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAutRepOfVecFun.lean#L20-L25

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_f0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutFormUCoef
import Definitions.hex_62.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleFiniteContinuousStatement
import Definitions.hex_fb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairingStatement
import Definitions.hex_5b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightModuleInvariantPairingStatement
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanRhoKInfU
import Definitions.hex_4d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepWeightEmbeddingStatement
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Definitions.hex_20.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutRepOfVecFun
import Theorems.hex_26.hex_d7.Thm_Formalism_FourierDecayAlt_Q_TInvW_coord
import Theorems.hex_a1.hex_ff.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_coord
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AutRec

theorem GlobalTheory.AutRec.continuous_coord_emb {E : Type} [Field E] [NumberField E] [IsCMField E] (τ : E →+* ℂ) :
    Continuous (coord (E := E) τ) := by sorry
