-- Prove2me | Theorems.hex_2b.hex_d0.Thm_Formalism_MainNotions_LetterSubstitution_liftMon_notin
-- name    : Formalism.MainNotions.LetterSubstitution.liftMon_notin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:45.083551+00:00
-- url     : https://prove2.me/theorems/2bd043c3-a665-5d8a-8321-f0cd05b174e1
-- title:
--   Letter Substitution: lift Mon notin
-- statement:
--   The Letter Substitution construction uses the lift Mon notin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/PhMonomialMul.lean#L191-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/PhMonomialMul.lean#L191-L193

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_2a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_PhMonomialMul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.TraceSpectra
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
  (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.LetterSubstitution.liftMon_notin (mo : TL J Dt.nL r × Fin r →₀ ℕ) (w : ML J Dt.nL r × Fin r)
    (hw : w ∉ Set.range Dt.liftVar) : liftMon Dt mo w = 0 := by sorry
