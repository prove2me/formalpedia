-- Prove2me | Theorems.hex_08.hex_bd.Thm_GlobalTheory_BigTop_Fun_LeafMMTie_mm_tie_alt
-- name    : GlobalTheory.BigTop.Fun.LeafMMTie.mm_tie_alt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:25:56.784102+00:00
-- url     : https://prove2.me/theorems/08bd308f-e855-5430-a647-8264d0b30f2c
-- title:
--   Leaf MMTie: mm tie alt
-- statement:
--   The Leaf MMTie construction uses the mm tie alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/MmTie.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/MmTie.lean#L23-L26

import Definitions.hex_bc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityAtFittedPoints
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_45.hex_b1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SettingAtPoint
import Definitions.hex_e0.hex_83.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LeafInfinitePlaceBound
import Definitions.hex_4e.hex_17.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_Realised
import Definitions.hex_8d.hex_8f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_MmTie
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
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.LeafMMTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.BigTop.Fun.LeafMMTie.mm_tie_alt : _root_.GlobalTheory.BigTop.Fun.SettingAtPoint → _root_.GlobalTheory.BigTop.Fun.LeafMinimalMass @GlobalTheory.BigTop.Fun.Comparison₂ := by sorry
