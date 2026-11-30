-- Prove2me | Theorems.hex_1d.hex_4f.Thm_Formalism_MainNotions_S_Inh_no_window_of_standard_hyp
-- name    : Formalism.MainNotions.S.Inh.no_window_of_standard_hyp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:18:33.67518+00:00
-- url     : https://prove2.me/theorems/1d4f79aa-16a8-4635-9cef-1fcc32b06341
-- title:
--   Inh: no window of standard hyp
-- statement:
--   The Inh construction uses the no window of standard hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L130-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/SixteenLeMulOfStdOfHypOfHyp0.lean#L130-L145

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_21.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_SixteenLeMulOfStdOfHypOfHyp0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.S.ThB
variable {eps : ℝ}

theorem Formalism.MainNotions.S.Inh.no_window_of_standard_hyp (Fm : FamP eps) (C0 Ch Cβ : ℝ) (h1 : 1 ≤ C0) (hR : ResidualStandingConditions Fm) (hs : Cβ * Ch < 16)
    (pStd : PX.StdHypS Fm (Fm.CYL + 1) (1 / 4) 3 (1 / 2) Fm.CTu C0 Ch Cβ) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ¬ Win Fm C0 x i := by sorry
