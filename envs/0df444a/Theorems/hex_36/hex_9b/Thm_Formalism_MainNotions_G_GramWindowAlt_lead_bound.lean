-- Prove2me | Theorems.hex_36.hex_9b.Thm_Formalism_MainNotions_G_GramWindowAlt_lead_bound
-- name    : Formalism.MainNotions.G.GramWindowAlt.lead_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:19:19.50218+00:00
-- url     : https://prove2.me/theorems/369b48a1-d999-5653-980c-0e1f1139995e
-- title:
--   Gram Window Alt: lead bound
-- statement:
--   The Gram Window Alt construction uses the lead bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/BinMatNatDegreeLe.lean#L45-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/BinMatNatDegreeLe.lean#L45-L81

import Definitions.hex_a5.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_PhiPair
import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe
import Theorems.hex_39.hex_16.Thm_Formalism_GM_MeanGammaLemmas_lead_bound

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
open Polynomial Finset Formalism.GM

theorem Formalism.MainNotions.G.GramWindowAlt.lead_bound (p : ℕ) [hp : Fact p.Prime] (n J : ℕ) (c : Fin n → Fin n → ℕ → ℚ_[p]) (d : Fin n → ℚ_[p])
    (hc : ∀ a b, c a b J = if a = b then d a else 0) (R Λ : ℝ) (hd : ∀ a, d a ≠ 0 ∧ -Real.logb p ‖d a‖ ≤ R)
    (hV : (J : ℝ) / ((p : ℝ) - 1) - padicValNat p J.factorial ≤ Λ) :
    (binMatK ℚ_[p] J c).det ≠ 0 ∧
      -Real.logb p ‖(binMatK ℚ_[p] J c).det.leadingCoeff‖ +
        ((binMatK ℚ_[p] J c).det.natDegree : ℝ) / ((p : ℝ) - 1) ≤ (n : ℝ) * (R + Λ) := by sorry
