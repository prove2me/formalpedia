-- Prove2me | Theorems.hex_36.hex_cf.Thm_Formalism_MainNotions_GlobalTheoryTheory_levels_pro_g_along_family
-- name    : Formalism.MainNotions.GlobalTheoryTheory.levels_pro_g_along_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:43:47.980807+00:00
-- url     : https://prove2.me/theorems/36cf67a7-8d9a-5aa4-b45d-d5b3c62f094d
-- title:
--   Global Theory Theory: levels pro g along family
-- statement:
--   The Global Theory Theory construction uses the levels pro g along family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1194-L1196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1194-L1196

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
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

theorem Formalism.MainNotions.GlobalTheoryTheory.levels_pro_g_along_family {eps : ℝ} (Fm : FamP eps) (C3 : ℝ) (h : StandardLattice.FamilyPartFour Fm C3) (x : ℝ) (hx : Fm.x1 < x)
    (i : Fm.Ix x) : StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev := by sorry
