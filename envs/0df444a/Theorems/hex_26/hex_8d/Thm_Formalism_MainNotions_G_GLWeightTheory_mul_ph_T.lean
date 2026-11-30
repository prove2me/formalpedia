-- Prove2me | Theorems.hex_26.hex_8d.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_ph_T
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_ph_T
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:40:56.971178+00:00
-- url     : https://prove2.me/theorems/268d3f0b-8b06-5ed2-be79-7a3fbaf9b1d5
-- title:
--   GLWeight Theory: mul ph T
-- statement:
--   The GLWeight Theory construction uses the mul ph T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IdentityEvaluationGenericMatrix.lean#L92-L95

import Definitions.hex_82.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MulLaurentSup
import Definitions.hex_81.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IdentityEvaluationGenericMatrix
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.mul_ph_T (R : Type*) [CommRing R] (n : ℕ) (k : ℤ) :
    mul_ph R n (LaurentPolynomial.T k) = LaurentPolynomial.T k := by sorry
