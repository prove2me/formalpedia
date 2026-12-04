-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.slice_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:13:11.134873+00:00
-- url     : https://prove2.me/submissions/63988a12-8561-4253-a45f-82e26e704336

import Definitions.hex_42.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_CloudBStepOfRho
import Definitions.hex_13.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FilterOfSupported
import Theorems.hex_f0.hex_fd.Thm_Formalism_MainNotions_TestSideCounting_slice_mul_left
import Theorems.hex_2d.hex_c7.Thm_Formalism_MainNotions_TestSideCounting_slice_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {K : Type} [Field K] {S τ : Type} [DecidableEq S] (A : Finset S)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (γ : MvPolynomial (S × τ) K →ₗ[K] K) (P Q : MvPolynomial (S × τ) K)
    (hP : P ∈ supported K {v : S × τ | v.1 ∈ A}) (hQ : Q ∈ supported K {v : S × τ | v.1 ∉ A}) :
    slice A γ (P * Q) = γ Q • P := by
  rw [slice_mul_left A γ P Q hP, slice_spec A γ Q hQ, mul_smul_comm, mul_one]
end Formalism.MainNotions.TestSideCounting
