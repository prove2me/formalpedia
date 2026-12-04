-- Prove2me | Theorems.hex_05.hex_e7.Thm_Formalism_MainNotions_Lnk_muRank_of_proviso
-- name    : Formalism.MainNotions.Lnk.muRank_of_proviso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:22:48.964167+00:00
-- url     : https://prove2.me/theorems/05e72e1f-5087-5fc6-b22c-3cba9a658ec3
-- title:
--   Lnk: mu Rank of proviso
-- statement:
--   The Lnk construction uses the mu Rank of proviso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean#L435-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean#L435-L454

import Definitions.hex_07.hex_00.Def_Formalism_SharpRestriction_GlobalSchurBounds_PrvFOfFamilyTheoremTiesEventualIncidenceTransport
import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GlobalSchurBounds_LossesSmallShares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ}

theorem Formalism.MainNotions.Lnk.muRank_of_proviso (Fm : FamP eps) {C0 : ℝ} (crystallineComparison : ℝ) (hC0 : 0 < C0)
    (cPr : ChosenProviso Fm C0) (hN : NuFullF Fm) (h10 : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison) (hS : GlobalTheoryTheory.SettingEventually Fm) :
    J.MuRank Fm := by sorry
