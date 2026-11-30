-- Prove2me | Theorems.hex_00.hex_83.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_itD_empty
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.itD_empty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:57:47.336743+00:00
-- url     : https://prove2.me/theorems/00836d92-3fd3-55dc-ba0d-c446b7a2d22e
-- title:
--   Tay: it D empty
-- statement:
--   The Tay construction uses the it D empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L376-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L376-L378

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.itD_empty (hi : ∀ p x, IterAt τ p x) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (β : σ →₀ ℕ) :
    itD R hi hR ∅ β = 1 := by sorry
