-- Prove2me | Theorems.hex_08.hex_df.Thm_GlobalTheory_RadialModule_radialModuleForm_of_xiExists
-- name    : GlobalTheory.RadialModule.radialModuleForm_of_xiExists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:56:58.662583+00:00
-- url     : https://prove2.me/theorems/08df010f-af56-5ab5-a162-d7eefaa98ce4
-- title:
--   Radial Module: radial Module Form of xi Exists
-- statement:
--   The Radial Module construction uses the radial Module Form of xi Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialModuleFormOfXiExists.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RadialModuleFormOfXiExists.lean#L46-L48

import Mathlib
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaIntegrandIntegrableOfXiExists
import Definitions.hex_f6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialModuleFormOfXiExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.RadialModule
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2

theorem GlobalTheory.RadialModule.radialModuleForm_of_xiExists (hXi : B.XiExists) : JC.RadialModuleForm := by sorry
