-- Prove2me | Theorems.hex_35.hex_6a.Thm_Formalism_MainNotions_flipOneThree_Pf_Psi_ys
-- name    : Formalism.MainNotions.flipOneThree.Pf.Psi_ys
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:57:17.689254+00:00
-- url     : https://prove2.me/theorems/356a2bce-8c92-5d07-b44b-5c106cc6b5eb
-- title:
--   Pf: Psi ys
-- statement:
--   The Pf construction uses the Psi ys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L26-L30

import Definitions.hex_bc.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TieDefs
import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial
variable (K : Type) [Field K] (m : ℕ)

theorem Formalism.MainNotions.flipOneThree.Pf.Psi_ys (f : MvPolynomial (Fin (m + 1)) K) :
    PsiXY K m (rename Sum.inr f) = blockEmb K false (aeval (covY K m) f) := by sorry
