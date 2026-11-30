-- Prove2me | Theorems.hex_06.hex_8e.Thm_P2M_Formalism_L2_SG_Pf_GV_vol_B__81bcd1373c47
-- name    : P2M_Formalism_L2_SG_Pf_GV_vol_B__81bcd1373c47
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:28:04.037696+00:00
-- url     : https://prove2.me/theorems/068ee760-af7b-5f87-9a1e-68cfdf9034a9
-- title:
--   P2 M Formalism L2 SG Pf GV vol B  81bcd1373c47: P2 M Formalism L2 SG Pf GV vol B  81bcd1373c47
-- statement:
--   The P2 M Formalism L2 SG Pf GV vol B  81bcd1373c47 construction uses the P2 M Formalism L2 SG Pf GV vol B  81bcd1373c47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstGVol.lean#L245-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstGVol.lean#L245-L294

import Mathlib
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_9e.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolP
import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_8a.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_UnGrpHaarProbExists
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.MainNotions.S ReciprocityTheory.ChartRestriction.DS Formalism.L2.SG.Pf.BH.Model
variable {k : ℕ}

theorem P2M_Formalism_L2_SG_Pf_GV_vol_B__81bcd1373c47 {ρ : ℝ} (hρ : 0 < ρ) : volume (Bρ k ρ) = (2 ^ Fintype.card (Low k))⁻¹ *
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card (Low k) + k))) ρ) := by sorry

alias «Formalism».«L2».«SG».«Pf».«GV».«vol_Bρ» := P2M_Formalism_L2_SG_Pf_GV_vol_B__81bcd1373c47
