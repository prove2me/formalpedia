-- Prove2me | Theorems.hex_19.hex_e1.Thm_Formalism_MainNotions_flipOneThree_Pf_ta_sat
-- name    : Formalism.MainNotions.flipOneThree.Pf.ta_sat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:05:17.024134+00:00
-- url     : https://prove2.me/theorems/19e12a69-ca2d-5629-a8a7-7ecee0c1644e
-- title:
--   Pf: ta sat
-- statement:
--   The Pf construction uses the ta sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TaIntOfRename.lean#L110-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/TaIntOfRename.lean#L110-L153

import Definitions.hex_47.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ExplicitMapOntoTwoLetterSpace
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Definitions.hex_b2.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaNuNextAdd
import Definitions.hex_4f.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TaIntOfRename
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.CountingSumsFrames.Har4 Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]

theorem Formalism.MainNotions.flipOneThree.Pf.ta_sat (w : O) (hw : Irreducible w) (m : ℕ) (hm : 1 ≤ m) (b : MvPolynomial (Fin (m + 1)) K)
    (h : ta_Int O (aeval (covY K m) b)) : ta_Int O b := by sorry
