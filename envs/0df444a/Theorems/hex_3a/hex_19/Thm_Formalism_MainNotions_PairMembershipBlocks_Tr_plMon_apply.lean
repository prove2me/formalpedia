-- Prove2me | Theorems.hex_3a.hex_19.Thm_Formalism_MainNotions_PairMembershipBlocks_Tr_plMon_apply
-- name    : Formalism.MainNotions.PairMembershipBlocks.Tr.plMon_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T05:49:17.50361+00:00
-- url     : https://prove2.me/theorems/3a197458-31ee-5366-a179-ea52a7753b8a
-- title:
--   Tr: pl Mon apply
-- statement:
--   The Tr construction uses the pl Mon apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L103-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DoubleMonomialApply.lean#L103-L106

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.PairMembershipBlocks.Tr
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.PairMembershipBlocks.Tr.plMon_apply (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) (a : Fin r) :
    plMon Fr p hk nL mo (x, a) = mo (aVar Fr hk nL x (Fin.castAdd K a)) / lowP Fr p x := by sorry
