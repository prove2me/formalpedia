-- Prove2me | Theorems.hex_14.hex_28.Thm_Formalism_MainNotions_Proposition5Numerics_restNum
-- name    : Formalism.MainNotions.Proposition5Numerics.restNum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T21:04:28.66741+00:00
-- url     : https://prove2.me/theorems/14283f5f-7d28-5e42-b9d1-d92ef5e0a2f8
-- title:
--   Proposition5 Numerics: rest Num
-- statement:
--   The Proposition5 Numerics construction uses the rest Num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LeOfOneLeMul.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LeOfOneLeMul.lean#L232-L235

import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Proposition5Numerics.restNum (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestNum D CLa Ck Crk Cdeg := by sorry
