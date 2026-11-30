-- Prove2me | Theorems.hex_07.hex_00.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Tay_itD_co
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.itD_co
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:57:44.799218+00:00
-- url     : https://prove2.me/theorems/07001fa3-b551-562a-ad51-2dc8d7717b74
-- title:
--   Tay: it D co
-- statement:
--   The Tay construction uses the it D co property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L388-L412
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L388-L412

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Tay.itD_co (hi : ∀ p x, IterAt τ p x) (hR : ∀ r : R, IsCst τ (algebraMap R A r)) (s : Finset σ)
    (β γ : σ →₀ ℕ) (x : A) : itD R hi hR s β (co τ γ x) =
      (∏ p ∈ s, (γ p + 1).ascFactorial (β p)) • co τ (γ + ∑ p ∈ s, Finsupp.single p (β p)) x := by sorry
