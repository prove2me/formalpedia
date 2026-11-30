-- Prove2me | Theorems.hex_3b.hex_22.Thm_Formalism_MainNotions_ArcLiftingSetup_lemma_M_prime_hypothesis
-- name    : Formalism.MainNotions.ArcLiftingSetup.lemma_M_prime_hypothesis
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:45:20.442423+00:00
-- url     : https://prove2.me/theorems/3b22df2c-c14e-5665-859f-345eccf468f6
-- title:
--   Arc Lifting Setup: lemma M prime hypothesis
-- statement:
--   The Arc Lifting Setup construction uses the lemma M prime hypothesis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DivisibilityInvariantMulLinear.lean#L263-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DivisibilityInvariantMulLinear.lean#L263-L265

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
import Theorems.hex_52.hex_f6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_lemma_M_prime_hypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.ArcLiftingSetup.lemma_M_prime_hypothesis (D : Formalism.BasicNotions.D7) (HW : Formalism.BasicNotions.HWOf D.loc) (F : Formalism.BasicNotions.FonOf D.loc D.locA HW) {C : ℝ} (hC : 8 ≤ C) (hLev : KillerLevL D.loc D.locA HW F)
    (hMod : KillerModL D.loc D.locA HW F) : adm8 D HW F C := by sorry
