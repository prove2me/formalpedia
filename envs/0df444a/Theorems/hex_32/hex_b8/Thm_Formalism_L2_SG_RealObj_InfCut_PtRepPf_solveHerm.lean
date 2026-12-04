-- Prove2me | Theorems.hex_32.hex_b8.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_solveHerm
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.solveHerm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:38.061095+00:00
-- url     : https://prove2.me/theorems/32b8fcee-29a9-5da7-bb22-dca413d72979
-- title:
--   Pt Rep Pf: solve Herm
-- statement:
--   The Pt Rep Pf construction uses the solve Herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L334-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L334-L392

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
import Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {m : ℕ}

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.solveHerm (Z Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hZ : IsUnit Z.det) (hQ : Qᴴ = Q)
    (hc : star (Z⁻¹ *ᵥ Pi.single (Fin.last m) 1) ⬝ᵥ (Q *ᵥ (Z⁻¹ *ᵥ Pi.single (Fin.last m) 1)) = 0) :
    ∃ A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, (∀ j, A (Fin.last m) j = 0) ∧ Zᴴ * A + Aᴴ * Z = Q := by sorry
