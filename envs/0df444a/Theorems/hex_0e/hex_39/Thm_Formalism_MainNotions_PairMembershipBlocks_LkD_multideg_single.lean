-- Prove2me | Theorems.hex_0e.hex_39.Thm_Formalism_MainNotions_PairMembershipBlocks_LkD_multideg_single
-- name    : Formalism.MainNotions.PairMembershipBlocks.LkD.multideg_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:20:09.800612+00:00
-- url     : https://prove2.me/theorems/0e397e07-f381-53b2-bcfe-a1e681761731
-- title:
--   Lk D: multideg single
-- statement:
--   The Lk D construction uses the multideg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MultidegSingle.lean#L28-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MultidegSingle.lean#L28-L49

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_2d.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MultidegSingle
import Theorems.hex_c7.hex_9a.Thm_Formalism_MainNotions_G_Joints_multideg_single
import Theorems.hex_2e.hex_be.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_single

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.PairMembershipBlocks.LkD
variable {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.PairMembershipBlocks.LkD.multideg_single (v : ι × Fin n) (k : ℕ) (x : ι) :
    multideg (Finsupp.single v k) x = if v.1 = x then k else 0 := by sorry
