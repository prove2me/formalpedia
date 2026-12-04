-- Prove2me | Theorems.hex_3d.hex_a8.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sloc_of_sset
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.sloc_of_sset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:38:17.82095+00:00
-- url     : https://prove2.me/theorems/3da84782-75e7-5964-8071-1f418d031ed2
-- title:
--   Energy Conv J: sloc of sset
-- statement:
--   The Energy Conv J construction uses the sloc of sset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L167-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L167-L181

import Mathlib
import Definitions.hex_45.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurableSetNotUH
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_0c.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SsetOfSloc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.RealObj.EnergyConvJ.sloc_of_sset (C : Choice X θ) (τ : D.what₂.Tau) (u : D.what₂.Word) (x : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
    (hx : Matrix.of (Tm C τ x) ∈ Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ)) :
    x ∈ Formalism.L2.SG.Pf.WuDec.Sloc X u (vOf X τ) := by sorry
