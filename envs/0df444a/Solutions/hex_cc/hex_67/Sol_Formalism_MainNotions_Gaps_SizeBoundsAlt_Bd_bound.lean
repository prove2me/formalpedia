-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.Bd_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:55:30.783771+00:00
-- url     : https://prove2.me/submissions/112b71a8-ecd2-4f54-905f-94a0cfe9c2c7

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (n : ∀ w, G w → ℝ)
variable {inc n}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (w : W) (hinj : Function.Injective (inc w)) (P : MvPolynomial ι R) (B : ℝ)
    (h : Bd inc n w P B) (z : (ι →₀ ℕ) →₀ G w) (hz : ∀ β, inc w (z β) = P.coeff β) :
    ∑ β ∈ z.support, n w (z β) ≤ B := by
  obtain ⟨c, c1, c2⟩ := h
  have : z = c := by
    ext β
    exact hinj ((hz β).trans (c1 β).symm)
  rw [this]
  exact c2
end Formalism.MainNotions.Gaps.SizeBoundsAlt
