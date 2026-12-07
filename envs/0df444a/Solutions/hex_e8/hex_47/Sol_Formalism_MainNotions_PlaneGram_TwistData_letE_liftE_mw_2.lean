-- Prove2me | solution 2 for Formalism.MainNotions.PlaneGram.TwistData.letE_liftE_mw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:47.700198+00:00
-- url     : https://prove2.me/submissions/9baf64e9-332d-4fea-8671-d680c64c6a2e

import Definitions.hex_5f.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_DigitPartMonomial
import Definitions.hex_8d.hex_2e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_CgeZeroIffIntegral
import Definitions.hex_43.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_DdivOnLetterMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K]
open Formalism.MainNotions.PlaneGram.TwistData
variable (D : TwistData K) (p : ℕ)
variable (t : D.Tau)
theorem solution (α : D.EA) :
    letE (D.liftE p α) (D.mw t) = divE (D.P p t) (letE α (Sum.inr t)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
