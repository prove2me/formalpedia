-- Prove2me | Theorems.hex_2c.hex_5a.Thm_Formalism_MainNotions_PairMembershipBlocks_modelLet_vec
-- name    : Formalism.MainNotions.PairMembershipBlocks.modelLet_vec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:18:40.630389+00:00
-- url     : https://prove2.me/theorems/2c5a05ba-5216-50cb-bd29-6b42e55b2b42
-- title:
--   Pair Membership Blocks: model Let vec
-- statement:
--   The Pair Membership Blocks construction uses the model Let vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TouchCOfMem.lean#L388-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/TouchCOfMem.lean#L388-L389

import Definitions.hex_60.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DigOKAddInl
import Definitions.hex_03.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TouchCOfMem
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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.PairMembershipBlocks.modelLet_vec (v0 : TL J Dt.nL r × Fin r) : Dt.modelLet.vec (Dt.liftVar v0).1 = Dt.trueLet.vec v0.1 := by sorry
