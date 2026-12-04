-- Prove2me | Theorems.hex_2d.hex_c5.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sub_one_mulVec_apply_eq_zero_of_mem_Sset
-- name    : Formalism.L2.SG.RealObj.EnergyConvJ.sub_one_mulVec_apply_eq_zero_of_mem_Sset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:26:37.816297+00:00
-- url     : https://prove2.me/theorems/2dc5d691-2d02-529c-84a4-7c0d4f610d2a
-- title:
--   Energy Conv J: sub one mul Vec apply eq zero of mem Sset
-- statement:
--   The Energy Conv J construction uses the sub one mul Vec apply eq zero of mem Sset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L75-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SsetOfSloc.lean#L75-L103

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
variable {k r : ℕ}

theorem Formalism.L2.SG.RealObj.EnergyConvJ.sub_one_mulVec_apply_eq_zero_of_mem_Sset {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    {M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hM : M ∈ Sset k r z) (i : Fin (2 * r + k + 1))
    (hi : r ≤ i.val) : ((M - 1) *ᵥ z) i = 0 := by sorry
