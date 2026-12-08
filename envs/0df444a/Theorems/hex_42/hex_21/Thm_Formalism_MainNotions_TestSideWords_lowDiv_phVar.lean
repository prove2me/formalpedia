-- Prove2me | Theorems.hex_42.hex_21.Thm_Formalism_MainNotions_TestSideWords_lowDiv_phVar
-- name    : Formalism.MainNotions.TestSideWords.lowDiv_phVar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:17:35.252191+00:00
-- url     : https://prove2.me/theorems/42217ba2-62bb-5900-b9f6-f34ff46d92f0
-- title:
--   Test Side Words: low Div ph Var
-- statement:
--   The Test Side Words construction uses the low Div ph Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L73-L82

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

theorem Formalism.MainNotions.TestSideWords.lowDiv_phVar (hG : GeoOK Fr p nL) (j : ℕ) (hj : j < Fr.J) (y : ℤ) (hy : y ∈ Fr.letters (j : ℤ))
    (c : Fin (m + 1)) (e : ℕ) :
    LowDiv Fr p hk nL (Finsupp.single (posOf n' y, c) (p ^ Fr.dist (j : ℤ) y * e)) := by sorry
