-- Prove2me | Theorems.hex_1a.hex_6c.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_gram
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.gram
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:40:58.487969+00:00
-- url     : https://prove2.me/theorems/1a6cc935-6b07-5bdc-a26b-5bb811996fd3
-- title:
--   Fr: gram
-- statement:
--   The Fr construction uses the gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L302-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L302-L317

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

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.gram (hA : ∀ j, Aα (Fin.last r) j = 0) (b c : Fin (r + 1)) :
    hJ ε (F.yv i0 Z Aα t b) (F.yv i0 Z Aα t c) =
      -(F.T : ℂ)⁻¹ * (star (Z (Fin.last r) b) * Z (Fin.last r) c) + (Zᴴ * Aα) b c + (Aαᴴ * Z) b c +
        star (t b) * t c := by sorry
