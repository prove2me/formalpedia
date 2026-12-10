-- Prove2me | Theorems.hex_29.hex_c6.Thm_Formalism_MainNotions_PairMembershipBlocks_eul_mono
-- name    : Formalism.MainNotions.PairMembershipBlocks.eul_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:23:24.059217+00:00
-- url     : https://prove2.me/theorems/29c6ebfa-a1c4-51d1-a26e-71650db9d309
-- title:
--   Pair Membership Blocks: eul mono
-- statement:
--   The Pair Membership Blocks construction uses the eul mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValuationGeOfLeAddOne.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ValuationGeOfLeAddOne.lean#L20-L21

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_df.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TwistSubXMemSupported
import Definitions.hex_4d.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValuationGeOfLeAddOne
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.TestSideWords.TwistedFiltration.G2
variable {σ R : Type*} [CommRing R]

theorem Formalism.MainNotions.PairMembershipBlocks.eul_mono (w : σ) (L : σ →₀ ℕ) (c : R) : X w * pderiv w (monomial L c) = monomial L (c * (L w : R)) := by sorry
