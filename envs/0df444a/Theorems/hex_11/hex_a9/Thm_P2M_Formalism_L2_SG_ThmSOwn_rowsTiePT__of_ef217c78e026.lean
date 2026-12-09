-- Prove2me | Theorems.hex_11.hex_a9.Thm_P2M_Formalism_L2_SG_ThmSOwn_rowsTiePT__of_ef217c78e026
-- name    : P2M_Formalism_L2_SG_ThmSOwn_rowsTiePT__of_ef217c78e026
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:39:55.469742+00:00
-- url     : https://prove2.me/theorems/11a92ff6-f590-560f-8dea-9dbf86631810
-- title:
--   P2 M Formalism L2 SG Thm SOwn rows Tie PT  of ef217c78e026: P2 M Formalism L2 SG Thm SOwn rows Tie PT  of ef217c78e026
-- statement:
--   The P2 M Formalism L2 SG Thm SOwn rows Tie PT  of ef217c78e026 construction uses the P2 M Formalism L2 SG Thm SOwn rows Tie PT  of ef217c78e026 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/CountT.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/CountT.lean#L41-L43

import Mathlib
import Definitions.hex_07.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinal
import Definitions.hex_53.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_CovolumeGaugeFrames
import Definitions.hex_e6.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarVolPf
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_0a.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_CountT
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
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.StandardLattice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_Formalism_L2_SG_ThmSOwn_rowsTiePT__of_ef217c78e026 {D : D7} (T : Formalism.L2.SG.SpectralTiesReal.STies D) (hI : InstTie T.X.B.I) (hq : 1 ≤ qqI T.X.B.I) :
    CountE.RowsTieP PLevT' D T.X.B := by sorry

alias «Formalism».«L2».«SG».«ThmSOwn».«rowsTiePT'_of» := P2M_Formalism_L2_SG_ThmSOwn_rowsTiePT__of_ef217c78e026
