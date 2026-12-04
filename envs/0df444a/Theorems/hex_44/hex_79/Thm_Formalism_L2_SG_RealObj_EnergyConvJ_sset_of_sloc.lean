-- Prove2me | Theorems.hex_44.hex_79.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sset_of_sloc
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.sset_of_sloc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:38:42.003316+00:00
-- url     : https://prove2.me/theorems/4479a986-753e-52dd-be43-dfa15e25dc63
-- title:
--   Energy Conv J: sset of sloc
-- statement:
--   The Energy Conv J construction uses the sset of sloc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L208-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L208-L230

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

theorem Formalism.L2.SG.RealObj.EnergyConvJ.sset_of_sloc (C : Choice X θ) (τ : D.what₂.Tau) (u : D.what₂.Word) (x : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)))
    (hx : x ∈ Formalism.L2.SG.Pf.WuDec.Sloc X u (vOf X τ)) :
    Matrix.of (Tm C τ x) ∈ Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by sorry
