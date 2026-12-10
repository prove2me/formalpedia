-- Prove2me | solution 2 for Formalism.MainNotions.Proposition5Numerics.kap_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:18.831309+00:00
-- url     : https://prove2.me/submissions/e6317bcd-a0e8-4722-ada3-3042996b16e4

import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_Proposition5Numerics_le_sq_of_one_le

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
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (N k ℓ : ℝ) (hN : 0 ≤ N) (hk : 1 ≤ k) (hℓ : 0 ≤ ℓ) : N * (k * (2 * ℓ)) ≤ 20 * (N * k ^ 2 * ℓ) := by
  have h1 := le_sq_of_one_le k hk
  have h2 : 0 ≤ N * ℓ := mul_nonneg hN hℓ
  have h3 : (N * ℓ) * k ≤ (N * ℓ) * k ^ 2 := mul_le_mul_of_nonneg_left h1 h2
  have h4 : 0 ≤ (N * ℓ) * k ^ 2 := mul_nonneg h2 (by positivity)
  nlinarith
end Formalism.MainNotions.Proposition5Numerics
