-- Prove2me | Theorems.hex_07.hex_ec.Thm_KStar_IdealValuations_exists_completion_map
-- name    : KStar.IdealValuations.exists_completion_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T23:46:19.179056+00:00
-- url     : https://prove2.me/theorems/07ec436f-be96-5653-bbf5-47d576eff7e2
-- title:
--   Ideal Valuations: exists completion map
-- statement:
--   The Ideal Valuations construction uses the exists completion map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocComplY.lean#L144-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/LocComplY.lean#L144-L191

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_dc.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemOfAdjoinTop
import Definitions.hex_e6.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocComplY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
variable {E : Type*} [Field E] [NumberField E]

theorem KStar.IdealValuations.exists_completion_map (v : HeightOneSpectrum (𝓞 E)) (j : E →+* PadicAlgCl l)
    (hj : ∀ x : 𝓞 E, ‖j (x : E)‖ < 1 ↔ x ∈ v.asIdeal) :
    ∃ J : v.adicCompletion E →+* PadicAlgCl l, Continuous J ∧
      (∀ x : E, J (algebraMap E _ x) = j x) ∧ J.fieldRange = (complField j).toSubfield := by sorry
