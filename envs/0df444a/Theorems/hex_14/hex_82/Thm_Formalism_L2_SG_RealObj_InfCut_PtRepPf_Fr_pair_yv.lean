-- Prove2me | Theorems.hex_14.hex_82.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_pair_yv
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.pair_yv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:41:50.709638+00:00
-- url     : https://prove2.me/theorems/14821ab8-1d14-502f-adf6-8a41232ae71e
-- title:
--   Fr: pair yv
-- statement:
--   The Fr construction uses the pair yv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L219-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean#L219-L224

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

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.Fr.pair_yv (x : Fin n → ℂ) (b : Fin (r + 1)) :
    hJ ε x (F.yv i0 Z Aα t b) =
      ∑ a, Z a b * hJ ε x (F.Fv a) + ∑ a, Aα a b * hJ ε x (F.E0 a) + t b * hJ ε x (F.wb i0) := by sorry
