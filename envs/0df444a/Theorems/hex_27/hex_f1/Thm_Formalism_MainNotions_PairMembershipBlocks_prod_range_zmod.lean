-- Prove2me | Theorems.hex_27.hex_f1.Thm_Formalism_MainNotions_PairMembershipBlocks_prod_range_zmod
-- name    : Formalism.MainNotions.PairMembershipBlocks.prod_range_zmod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:51:32.896599+00:00
-- url     : https://prove2.me/theorems/27f10e32-43a9-5a00-bc31-6d566643583b
-- title:
--   Pair Membership Blocks: prod range zmod
-- statement:
--   The Pair Membership Blocks construction uses the prod range zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ProdRangeZmod.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/ProdRangeZmod.lean#L17-L20

import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_1b.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_PlMonPsiExpPAdd
import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting
  Formalism.MainNotions.TraceSpectra

theorem Formalism.MainNotions.PairMembershipBlocks.prod_range_zmod {M : Type*} [CommMonoid M] (J : ℕ) [NeZero J] (f : ℕ → M) :
    ∏ i ∈ Finset.range J, f i = ∏ j : ZMod J, f j.val := by sorry
