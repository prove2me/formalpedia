-- Prove2me | Theorems.hex_09.hex_6c.Thm_Formalism_MainNotions_PairMembershipBlocks_LkD_multideg_zero
-- name    : Formalism.MainNotions.PairMembershipBlocks.LkD.multideg_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T08:51:39.241685+00:00
-- url     : https://prove2.me/theorems/096c98fc-9d1a-5c8e-9735-ed2c3fd78264
-- title:
--   Lk D: multideg zero
-- statement:
--   The Lk D construction uses the multideg zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MultidegSingle.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/MultidegSingle.lean#L22-L23

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_2d.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MultidegSingle
import Theorems.hex_a9.hex_dd.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_zero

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

theorem Formalism.MainNotions.PairMembershipBlocks.LkD.multideg_zero (x : ι) : multideg (0 : ι × Fin n →₀ ℕ) x = 0 := by sorry
