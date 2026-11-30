-- Prove2me | Theorems.hex_24.hex_04.Thm_UpperTheory_Reformulated_B_ConjugateRootZeroSecond_rt0_conj_neg_ne_zero
-- name    : UpperTheory.Reformulated.B.ConjugateRootZeroSecond.rt0_conj_neg_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:21.708708+00:00
-- url     : https://prove2.me/theorems/240464de-1151-5605-a6f6-1e6f8ab8685d
-- title:
--   Conjugate Root Zero Second: rt0 conj neg ne zero
-- statement:
--   The Conjugate Root Zero Second construction uses the rt0 conj neg ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateRootZeroSecond.lean#L4-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugateRootZeroSecond.lean#L4-L20

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_de.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugateRootZeroSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ConjugateRootZeroSecond.rt0_conj_neg_ne_zero :
    ∀ {E : Type} [inst : Field E] [inst_1 : NumberField E] [inst_2 : NumberField.IsCMField E]
      (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E), (starRingEnd ℂ : ℂ → ℂ) H.rt0 = -H.rt0 := by sorry
