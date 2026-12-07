-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.hs_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:37:55.062649+00:00
-- url     : https://prove2.me/submissions/6c6f0440-c98f-494c-9cae-5d6db0243f8c

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay
open MvPowerSeries Finset.HasAntidiagonal
variable {σ : Type*} {A : Type*} [CommRing A]
variable (R : Type*) [CommRing R] [Algebra R A]
theorem solution (τ : A →+* MvPowerSeries σ A) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (β : σ →₀ ℕ) (x : A) :
    hs R τ hR β x = co τ β x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
