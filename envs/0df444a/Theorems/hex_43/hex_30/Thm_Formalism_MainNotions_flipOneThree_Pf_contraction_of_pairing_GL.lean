-- Prove2me | Theorems.hex_43.hex_30.Thm_Formalism_MainNotions_flipOneThree_Pf_contraction_of_pairing_GL
-- name    : Formalism.MainNotions.flipOneThree.Pf.contraction_of_pairing_GL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:36:57.485271+00:00
-- url     : https://prove2.me/theorems/43305516-208b-5a31-a081-259205c22c09
-- title:
--   Pf: contraction of pairing GL
-- statement:
--   The Pf construction uses the contraction of pairing GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ModelIdentificationHolds.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/ModelIdentificationHolds.lean#L18-L20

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

theorem Formalism.MainNotions.flipOneThree.Pf.contraction_of_pairing_GL (hPh : QPh) (hCO : CartanOnto) : ContractionStandardLattice := by sorry
