-- Prove2me | Theorems.hex_0a.hex_d0.Thm_Formalism_L2_SG_Pf_GV_vol_ball_eq
-- name    : Formalism.L2.SG.Pf.GV.vol_ball_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:34:16.861184+00:00
-- url     : https://prove2.me/theorems/0ad04f6d-d9b1-58b6-a0d8-818c5d3bed44
-- title:
--   GV: vol ball eq
-- statement:
--   The GV construction uses the vol ball eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstGVolMt.lean#L677-L686
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstGVolMt.lean#L677-L686

import Mathlib
import Definitions.hex_30.hex_36.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVol
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
import Definitions.hex_34.hex_f0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHGlue
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_7c.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstGVolMt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GV
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S
variable {k r : ℕ}

theorem Formalism.L2.SG.Pf.GV.vol_ball_eq (ρ : ℝ) : volume (Metric.ball (0 : ↥(lieE (SW k r))) ρ) =
    volume (Metric.ball (0 : ↥(Gauge.gLie (εT k))) ρ) := by sorry
