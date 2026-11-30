-- Prove2me | Theorems.hex_3e.hex_62.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_rename_inr_hom
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_rename_inr_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:14.048439+00:00
-- url     : https://prove2.me/theorems/3e62cd35-f275-576a-bb06-5be9fa5444dd
-- title:
--   Pf: ta rename inr hom
-- statement:
--   The Pf construction uses the ta rename inr hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L103-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ExplicitMapOntoTwoLetterSpace.lean#L103-L117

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

theorem Formalism.MainNotions.flipOneThree.Pf.ta_rename_inr_hom {K : Type} [Field K] {k Q : ℕ} (f : MvPolynomial (Fin k) K) (h : f.IsHomogeneous Q) :
    IsWeightedHomogeneous (wXY k) (rename Sum.inr f : PolXY K k) (0, Q) := by sorry
