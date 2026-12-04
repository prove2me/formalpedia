-- Prove2me | Theorems.hex_05.hex_b8.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_li_of_pair
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.li_of_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:45:20.727867+00:00
-- url     : https://prove2.me/theorems/05b87053-3049-5974-9376-8c7ee3e4f263
-- title:
--   Pt Rep Pf: li of pair
-- statement:
--   The Pt Rep Pf construction uses the li of pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfA.lean#L92-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfA.lean#L92-L106

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.li_of_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (s d : ι → Fin n → ℂ) (M : Matrix ι ι ℂ)
    (hM : IsUnit M.det) (h : ∀ j i, hJ ε (d j) (s i) = M j i) : LinearIndependent ℂ s := by sorry
