-- Prove2me | solution 1 for GlobalTheory.NormSum.Pair.term_mul_intG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:15:16.962971+00:00
-- url     : https://prove2.me/submissions/310bf87a-97c2-4870-94b6-b3a8670ddc36

import Mathlib
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ}
namespace GlobalTheory.NormSum
namespace Pair
theorem _root_.solution (P : Pair D cc δ t0 Q) (hF : P.F ∈ TT D (tor0 D cc δ) P.a P.d) (x : GA D P.a) {k : GA D P.a}
    (hk : k ∈ intG D P.a) (h : GA D P.d) (T : Tup D P.a P.d P.n) : P.term (x * k) h T = P.term x h T := by
  have := P.W.mul x k h 1 P.F hF
  rw [mul_one, P.fix k hk] at this
  rw [Pair.term, Pair.term, this]
end Pair
end GlobalTheory.NormSum
