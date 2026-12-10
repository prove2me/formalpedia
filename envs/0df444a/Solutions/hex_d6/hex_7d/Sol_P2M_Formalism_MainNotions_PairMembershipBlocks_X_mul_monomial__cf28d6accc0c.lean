-- Prove2me | solution 1 for P2M_Formalism_MainNotions_PairMembershipBlocks_X_mul_monomial__cf28d6accc0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:13:39.170238+00:00
-- url     : https://prove2.me/submissions/43a45adf-ad80-4ba6-bd88-441066e5e368

import Definitions.hex_aa.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_NoOpStep
import Definitions.hex_e3.hex_76.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffMonomial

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
variable {σ τ Kf : Type} [Field Kf]
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution {R : Type} [CommSemiring R] (v : σ) (u : σ →₀ ℕ) (a : R) :
    (X v : MvPolynomial σ R) * monomial u a = monomial (Finsupp.single v 1 + u) a := by
  rw [X, monomial_mul, one_mul]
end Formalism.MainNotions.PairMembershipBlocks
