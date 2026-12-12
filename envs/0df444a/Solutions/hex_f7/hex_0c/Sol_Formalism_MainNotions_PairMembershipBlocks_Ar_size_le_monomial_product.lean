-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.Ar.size_le_monomial_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:42:19.348552+00:00
-- url     : https://prove2.me/submissions/45aca460-2449-4277-b41c-e2f269a7cea5

import Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
import Definitions.hex_cb.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FortyEightBoundArith
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.PairMembershipBlocks.Ar
namespace Formalism.MainNotions.PairMembershipBlocks.Ar
theorem _root_.solution (C k r N Q cS e Y : ℝ) (hC : 1 ≤ C) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hcS : 1 ≤ cS) (he : 0 ≤ e) (hY : 0 ≤ Y) : Y * k ^ 2 * Q ≤ C * k ^ 3 * r ^ 2 * N * Q ^ 5 * (cS + e) * Y := by
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hQ4 : 1 ≤ Q ^ 4 := one_le_pow₀ hQ
  have hce : 1 ≤ cS + e := by linarith
  have hf : 1 ≤ C * k * r ^ 2 * N * Q ^ 4 * (cS + e) := by
    calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ C * k * r ^ 2 * N * Q ^ 4 * (cS + e) := by gcongr
  have h0 : 0 ≤ Y * k ^ 2 * Q := by positivity
  calc Y * k ^ 2 * Q = Y * k ^ 2 * Q * 1 := by ring
    _ ≤ Y * k ^ 2 * Q * (C * k * r ^ 2 * N * Q ^ 4 * (cS + e)) := mul_le_mul_of_nonneg_left hf h0
    _ = _ := by ring
end Formalism.MainNotions.PairMembershipBlocks.Ar
