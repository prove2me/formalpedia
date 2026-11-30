-- Prove2me | Theorems.hex_03.hex_ad.Thm_Formalism_MainNotions_flipOneThree_Pf_theorem_I_of_contraction
-- name    : Formalism.MainNotions.flipOneThree.Pf.theorem_I_of_contraction
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:37:13.238074+00:00
-- url     : https://prove2.me/theorems/03ad7779-e853-54c0-927f-8271a7219a0f
-- title:
--   Pf: theorem I of contraction
-- statement:
--   The Pf construction uses the theorem I of contraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ModelIdentificationHolds.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ModelIdentificationHolds.lean#L22-L23

import Definitions.hex_cb.hex_15.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TheoremIOfTwoLetterClausesContraction
import Definitions.hex_3c.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TwoLetterLatticeGaussInverse
import Definitions.hex_23.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ContractionOfPairingLemmas
import Definitions.hex_af.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubCoeffP
import Definitions.hex_60.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ImportsAlt
import Definitions.hex_6c.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_SubYDPsiMonomial
import Definitions.hex_88.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_TopLinePOf
import Definitions.hex_ea.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetYNeZero
import Definitions.hex_b5.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DetFactsP
import Definitions.hex_e7.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ModelIdentificationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.theorem_I_of_contraction (D : Formalism.BasicNotions.D7) (hQ : ContractionStandardLattice) : SecondPartClosed D := by sorry
