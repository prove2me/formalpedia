-- Prove2me | Theorems.hex_43.hex_8b.Thm_Formalism_MainNotions_G_GramWindowAlt_norm_ge_of_gt
-- name    : Formalism.MainNotions.G.GramWindowAlt.norm_ge_of_gt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:15:59.256528+00:00
-- url     : https://prove2.me/theorems/438b14a3-b4f5-5ee6-8d94-f13876c49aaa
-- title:
--   Gram Window Alt: norm ge of gt
-- statement:
--   The Gram Window Alt construction uses the norm ge of gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/GramWindow2Proved.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/GramWindow2Proved.lean#L16-L29

import Definitions.hex_38.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2
import Definitions.hex_f5.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_GramWindow2Proved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type}

theorem Formalism.MainNotions.G.GramWindowAlt.norm_ge_of_gt (d : ℚ_[p]) (k : ℤ) (h : (p : ℝ) ^ (-((k : ℝ) + 1)) < ‖d‖) : (p : ℝ) ^ (-k) ≤ ‖d‖ := by sorry
