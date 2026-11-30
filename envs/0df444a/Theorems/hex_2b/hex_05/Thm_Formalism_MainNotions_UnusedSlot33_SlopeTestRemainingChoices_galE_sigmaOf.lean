-- Prove2me | Theorems.hex_2b.hex_05.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_galE_sigmaOf
-- name    : Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.galE_sigmaOf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:04:20.937202+00:00
-- url     : https://prove2.me/theorems/2b0593d3-d75b-5a57-bafc-52ca3e7ab12d
-- title:
--   Slope Test Remaining Choices: gal E sigma Of
-- statement:
--   The Slope Test Remaining Choices construction uses the gal E sigma Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SecondPropositionEveryLocalisation.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SecondPropositionEveryLocalisation.lean#L71-L73

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
variable (D : D7)

theorem Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.galE_sigmaOf (g : D.R.GG) :
    D.host.galE (D.host.sigmaOf g) = g := by sorry
