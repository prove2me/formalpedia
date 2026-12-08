-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.normal_degree_zero_X_abnormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:20:07.739518+00:00
-- url     : https://prove2.me/submissions/f4c553c4-fc15-4846-918a-be0e5e864e8f

import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul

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
theorem _root_.solution {r : ℕ} (v : TV n' k) (hv : ¬ IsNormal r v) : (X v : MvPolynomial (TV n' k) R) ∈ NDsub R n' k r 0 := by
  rw [NDsub, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : m ∈ ({Finsupp.single v 1} : Finset (TV n' k →₀ ℕ)) :=
    MvPolynomial.support_monomial_subset (R := R) hm
  rw [Finset.mem_singleton] at hm'
  subst hm'
  show normDeg r (Finsupp.single v 1) ≤ 0
  unfold normDeg
  rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton, if_neg hv]
end Formalism.MainNotions.TestSideCounting
