-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.chi_conj_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:33:48.458769+00:00
-- url     : https://prove2.me/submissions/767c26db-3b6d-4e29-93a6-33c353015bb5

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_2d.hex_16.Thm_Formalism_MainNotions_flipTwoThree_conj_circleChar_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open MeasureTheory Complex
variable {ι : Type} [Fintype ι]
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (e e' : ι →₀ ℕ) (θ : ι → ℝ) :
    (starRingEnd ℂ) (chi e θ) * chi e' θ = ∏ g, E1 ((e' g : ℤ) - (e g : ℤ)) (θ g) := by
  unfold chi
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun g _ => conj_circleChar_mul _ _ _
end Formalism.MainNotions.flipTwoThree
