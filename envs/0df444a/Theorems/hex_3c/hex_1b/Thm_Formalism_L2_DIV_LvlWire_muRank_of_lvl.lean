-- Prove2me | Theorems.hex_3c.hex_1b.Thm_Formalism_L2_DIV_LvlWire_muRank_of_lvl
-- name    : Formalism.L2.DIV.LvlWire.muRank_of_lvl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:22.130608+00:00
-- url     : https://prove2.me/theorems/3c1b0616-b4b8-5c98-a5a0-4d7030949392
-- title:
--   Lvl Wire: mu Rank of lvl
-- statement:
--   The Lvl Wire construction uses the mu Rank of lvl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/NoColumnCase/LvlWire.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/NoColumnCase/LvlWire.lean#L47-L49

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_f7.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_HeckeRamifiedZeroAll
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_87.hex_0d.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_NoColumnCase_LvlWire
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LvlWire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}

theorem Formalism.L2.DIV.LvlWire.muRank_of_lvl (Fm : FamP eps) {C0 : ℝ} (hC0 : 0 < C0) (cPr : ChosenProviso Fm C0) (hE : J.LvlF Fm) (hTu : TuSize Fm) :
    J.MuRank Fm := by sorry
