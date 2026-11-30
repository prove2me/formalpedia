-- Prove2me | Theorems.hex_06.hex_2a.Thm_Formalism_MainNotions_N_finrank_Mj
-- name    : Formalism.MainNotions.N.finrank_Mj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:51.941601+00:00
-- url     : https://prove2.me/theorems/062a3f13-46de-5c56-ba8f-85842821cacd
-- title:
--   N: finrank Mj
-- statement:
--   The N construction uses the finrank Mj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L518-L528
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ThetaScalarFamilyOfEigenvalue.lean#L518-L528

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_39.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ExportFamilies
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_fe.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_SumRepresentations
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_37.hex_a9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ThetaScalarFamilyOfEigenvalue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions Filter Topology

theorem Formalism.MainNotions.N.finrank_Mj (D : D7) (X : DivX D) (hR : DV.MjRank D X) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) :
    Module.finrank ℂ (D.what₂.Mj j) = D.what₂.D0 := by sorry
