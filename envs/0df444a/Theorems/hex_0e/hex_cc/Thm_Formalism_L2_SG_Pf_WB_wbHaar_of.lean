-- Prove2me | Theorems.hex_0e.hex_cc.Thm_Formalism_L2_SG_Pf_WB_wbHaar_of
-- name    : Formalism.L2.SG.Pf.WB.wbHaar_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:34:10.789864+00:00
-- url     : https://prove2.me/theorems/0eccd576-bdeb-5d2e-9b01-9f3479c0aa91
-- title:
--   WB: wb Haar of
-- statement:
--   The WB construction uses the wb Haar of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstWb.lean#L25-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstWb.lean#L25-L48

import Mathlib
import Definitions.hex_9f.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWbB
import Definitions.hex_1c.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstWb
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
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WB
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf

theorem Formalism.L2.SG.Pf.WB.wbHaar_of (hI : RankGauge) (hS : GaugeShiftW) (hR : RhsWLim) : WbHaar := by sorry
