-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.expFact_fintype
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:48:32.323482+00:00
-- url     : https://prove2.me/submissions/f5679a57-4fb1-4a96-bdb7-1da6612a3f22

import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
import Definitions.hex_3f.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LevImgCoeffBigM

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
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution {σ : Type} [Fintype σ] (b : σ →₀ ℕ) : expFact b = ∏ v, (b v).factorial := by
  unfold expFact
  exact Finsupp.prod_fintype _ _ (fun _ => Nat.factorial_zero)
end Formalism.MainNotions.Proposition5Numerics
