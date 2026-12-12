-- Prove2me | Theorems.hex_01.hex_46.Thm_Formalism_MainNotions_PairMembershipBlocks_LkD_multideg_add
-- name    : Formalism.MainNotions.PairMembershipBlocks.LkD.multideg_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:52:02.612518+00:00
-- url     : https://prove2.me/theorems/0146443c-7ccc-50a0-b2a4-df285acc50c3
-- title:
--   Lk D: multideg add
-- statement:
--   The Lk D construction uses the multideg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MultidegSingle.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MultidegSingle.lean#L19-L20

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_2d.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MultidegSingle
import Theorems.hex_2c.hex_61.Thm_Formalism_MainNotions_G_Joints_multideg_add
import Theorems.hex_b5.hex_35.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_add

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

theorem Formalism.MainNotions.PairMembershipBlocks.LkD.multideg_add (a b : ι × Fin n →₀ ℕ) (x : ι) : multideg (a + b) x = multideg a x + multideg b x := by sorry
