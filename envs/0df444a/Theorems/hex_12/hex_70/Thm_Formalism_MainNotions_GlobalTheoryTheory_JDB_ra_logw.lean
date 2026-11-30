-- Prove2me | Theorems.hex_12.hex_70.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_logw
-- name    : Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_logw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:01:39.221289+00:00
-- url     : https://prove2.me/theorems/1270211f-228b-5f76-918a-053bd8150831
-- title:
--   JDB: ra logw
-- statement:
--   The JDB construction uses the ra logw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L397-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/FamilyPartFiveOfExplicitConstants.lean#L397-L452

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.GlobalTheoryTheory.JDB.ra_logw {D : D7} (L : SizeData₂ D) (S : SizesAt L)
    (hy : 4 * (1 + 9 / L.sc.eps) ≤ L.sc.x ^ (L.sc.eps / 3)) :
    3 / 4 * L.sc.L ≤ Real.log (L.sc.w'' D.R.n) := by sorry
