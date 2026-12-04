-- Prove2me | Theorems.hex_23.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p2
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.p2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:41:43.082074+00:00
-- url     : https://prove2.me/theorems/236b90b9-1ab0-5efd-b2b6-afa3651d287e
-- title:
--   Fr: p2
-- statement:
--   The Fr construction uses the p2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L240-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L240-L260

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
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε}
open Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr
variable {r k : ℕ} (F : Fr ε r k)
variable (i0 : Fin k) (Z Aα : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (t : Fin (r + 1) → ℂ)

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.p2 (hA : ∀ j, Aα (Fin.last r) j = 0) (a c : Fin (r + 1)) :
    hJ ε (F.Fv a) (F.yv i0 Z Aα t c) =
      (if a = Fin.last r then -(F.T : ℂ)⁻¹ * Z (Fin.last r) c else 0) + Aα a c := by sorry
