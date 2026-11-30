-- Prove2me | Theorems.hex_1e.hex_65.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_frob_sum
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.sx_frob_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:34:31.114878+00:00
-- url     : https://prove2.me/theorems/1e659489-607d-4a48-a9ff-80a5ee5e68a6
-- title:
--   Pf: sx frob sum
-- statement:
--   The Pf construction uses the sx frob sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FrobeniusCongruenceWitt.lean#L102-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/FrobeniusCongruenceWitt.lean#L102-L122

import Definitions.hex_30.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TwoSumsCondition
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF altF)
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.MainNotions.FormalGroupSystem.Pf.sx_frob_sum {ι α K' : Type} [Field K'] (R : Subring K') (s : Finset α) (x : α → MvPowerSeries ι K')
    (hx : ∀ i ∈ s, IntR R (x i)) :
    ∃ Y, IntR R Y ∧ (∑ i ∈ s, x i) ^ p = ∑ i ∈ s, x i ^ p + MvPowerSeries.C (p : K') * Y := by sorry
