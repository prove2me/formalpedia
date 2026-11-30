-- Prove2me | Theorems.hex_19.hex_f0.Thm_Formalism_FG_HeightVAux_subst_shift_shiftLog
-- name    : Formalism.FG.HeightVAux.subst_shift_shiftLog
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:40:31.491222+00:00
-- url     : https://prove2.me/theorems/19f04ae0-26c6-445c-9b86-5559ddb4e6e7
-- title:
--   Height VAux: subst shift shift Log
-- statement:
--   The Height VAux construction uses the subst shift shift Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalGroupWitt/FormalGroupWittProofs/HeightV.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FormalGroupWitt/FormalGroupWittProofs/HeightV.lean#L17-L44

import Definitions.hex_3c.hex_07.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_FunctionalEquationHomVector
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_32.hex_31.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_ShiftFE
import Definitions.hex_92.hex_9a.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_FrobSqV
import Definitions.hex_58.hex_e7.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_CongrV
import Definitions.hex_65.hex_ad.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_HeightV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FG Formalism.FG.HeightVAux
open MvPowerSeries Formalism.G Formalism.LT
variable {K : Type*} [Field K] {l m : ℕ} [NeZero m]

theorem Formalism.FG.HeightVAux.subst_shift_shiftLog (hl : 2 ≤ l) (j : ZMod m) :
    subst (fun k : ZMod m => (X (k - 1) : MvPowerSeries (ZMod m) K)) (shiftLog K l m j) =
      shiftLog K l m (j - 1) := by sorry
