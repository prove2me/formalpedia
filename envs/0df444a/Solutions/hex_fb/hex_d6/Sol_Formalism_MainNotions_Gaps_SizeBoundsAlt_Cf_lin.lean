-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.Cf_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:23.972756+00:00
-- url     : https://prove2.me/submissions/03c65d19-2001-4fe3-ab09-cb8819127e71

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
import Theorems.hex_3d.hex_26.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gp_Cf_sum
import Theorems.hex_86.hex_f8.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_gp_Cf_monomial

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
  (inc : ∀ w, G w →+ R) (Pr : ∀ w, G w → Prop)
variable {inc Pr}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (p0 : ∀ w, Pr w 0) (padd : ∀ w x y, Pr w x → Pr w y → Pr w (x + y)) {N : ℕ} {wL : W}
    (x : Fin N → ι) (w : Fin N → G wL) (hw : ∀ j, Pr wL (w j)) :
    Cf inc Pr wL (∑ j, MvPolynomial.X (x j) * MvPolynomial.C (inc wL (w j))) := by
  refine gp_Cf_sum p0 padd Finset.univ _ fun j _ => ?_
  rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial]
  exact gp_Cf_monomial p0 wL _ _ (hw j)
end Formalism.MainNotions.Gaps.SizeBoundsAlt
