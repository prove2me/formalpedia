-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.normal_degree_zero_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:52:53.198017+00:00
-- url     : https://prove2.me/submissions/5757bd29-2996-41b9-bc33-1c5c10ecb4cd

import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
import Theorems.hex_3c.hex_4a.Thm_Formalism_MainNotions_TestSideCounting_normal_degree_zero_one
import Theorems.hex_49.hex_90.Thm_Formalism_MainNotions_TestSideCounting_normal_degree_zero_mul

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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {r : ℕ} {P : MvPolynomial (TV n' k) R} (hP : P ∈ NDsub R n' k r 0) (n : ℕ) :
    P ^ n ∈ NDsub R n' k r 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact normal_degree_zero_one r
  | succ n ih =>
    rw [pow_succ]
    exact normal_degree_zero_mul ih hP
end Formalism.MainNotions.TestSideCounting
