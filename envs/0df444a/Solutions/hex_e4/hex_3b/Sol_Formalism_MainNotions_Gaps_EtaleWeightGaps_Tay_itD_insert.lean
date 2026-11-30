-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.itD_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:44:41.799835+00:00
-- url     : https://prove2.me/submissions/ff6ca2c3-fa89-4d75-8d1c-222767abe16b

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
variable {τ : A →+* MvPowerSeries σ A}
variable (R : Type*) [CommRing R] [Algebra R A]
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay
theorem _root_.solution [DecidableEq σ] (hi : ∀ p x, IterAt τ p x) (hR : ∀ r : R, IsCst τ (algebraMap R A r))
    {s : Finset σ} {a : σ} (ha : a ∉ s) (β : σ →₀ ℕ) :
    itD R hi hR (insert a s) β = hs R τ hR (Finsupp.single a 1) ^ β a * itD R hi hR s β := by
  unfold itD
  first
    | exact Finset.noncommProd_insert_of_notMem _ _ _ _ ha
    | exact Finset.noncommProd_insert_of_not_mem _ _ _ _ ha
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay
