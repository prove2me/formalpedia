-- Prove2me | Theorems.hex_18.hex_f5.Thm_Formalism_MainNotions_TestSideWords_LD_prod
-- name    : Formalism.MainNotions.TestSideWords.LD_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:17:34.555334+00:00
-- url     : https://prove2.me/theorems/18f567ff-e24d-5d6d-8f46-e66db168cee3
-- title:
--   Test Side Words: LD prod
-- statement:
--   The Test Side Words construction uses the LD prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L114-L120

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_3a.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.PlaneGramData Formalism.MainNotions.Pf14
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.TestSideWords.LD_prod {R : Type*} [CommSemiring R] {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial (TV n' (m + 1)) R)
    (h : ∀ i ∈ s, LD Fr p hk nL (f i)) : LD Fr p hk nL (∏ i ∈ s, f i) := by sorry
