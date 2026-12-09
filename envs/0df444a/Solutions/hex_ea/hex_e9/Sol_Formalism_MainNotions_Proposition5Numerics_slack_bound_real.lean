-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.slack_bound_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:41:40.212161+00:00
-- url     : https://prove2.me/submissions/b903b20f-fb87-44f4-981c-39cd90849dcb

import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint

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
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ}
  {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (r : ℕ) (x c s : ℝ) (h1 : x ≤ s / 8) (h2 : 100 * (r : ℝ) ^ 2 * c ≤ s) (hr : 2 ≤ r) (hc : 0 ≤ c) :
    x + 26 * (r : ℝ) * c ≤ 3 / 8 * s := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : 26 * (r : ℝ) * c ≤ 25 * (r : ℝ) ^ 2 * c := by
    have : 26 * (r : ℝ) ≤ 25 * (r : ℝ) ^ 2 := by nlinarith
    nlinarith
  nlinarith
end Formalism.MainNotions.Proposition5Numerics
