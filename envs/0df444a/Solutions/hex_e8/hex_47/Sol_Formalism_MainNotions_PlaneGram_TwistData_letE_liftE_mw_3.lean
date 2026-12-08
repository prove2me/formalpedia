-- Prove2me | solution 3 for Formalism.MainNotions.PlaneGram.TwistData.letE_liftE_mw
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:12:46.235907+00:00
-- url     : https://prove2.me/submissions/4a00de3c-e961-4dd9-914f-c6a9a7365c3f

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold letE; try unfold D.liftE; try unfold D.mw; first | rfl | ring | abel | norm_num | simp_all | grind)
