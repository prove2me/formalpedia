-- Prove2me | Theorems.hex_2e.hex_86.Thm_Formalism_MainNotions_GlobalTheoryTheory_muRank_of_chosen
-- name    : Formalism.MainNotions.GlobalTheoryTheory.muRank_of_chosen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:35:58.506745+00:00
-- url     : https://prove2.me/theorems/2e86fbd5-19e9-5678-8b3b-3f65eac48e14
-- title:
--   Global Theory Theory: mu Rank of chosen
-- statement:
--   The Global Theory Theory construction uses the mu Rank of chosen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1330-L1350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsL.lean#L1330-L1350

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

theorem Formalism.MainNotions.GlobalTheoryTheory.muRank_of_chosen {eps : ℝ} (Fm : FamP eps) {C0 CH : ℝ} (crystallineComparison : ℝ) (hC0 : 0 < C0)
    (hCh : ChosenE Fm C0 CH) (hN : NuFullF Fm) (h10 : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison) (hS : SettingEventually Fm) :
    J.MuRank Fm := by sorry
