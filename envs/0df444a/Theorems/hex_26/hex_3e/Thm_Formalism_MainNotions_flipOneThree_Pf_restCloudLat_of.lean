-- Prove2me | Theorems.hex_26.hex_3e.Thm_Formalism_MainNotions_flipOneThree_Pf_restCloudLat_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.restCloudLat_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:04:08.30513+00:00
-- url     : https://prove2.me/theorems/263e4bba-dc7c-520d-af72-18c9fd3c20a3
-- title:
--   Pf: rest Cloud Lat of
-- statement:
--   The Pf construction uses the rest Cloud Lat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CloudB.lean#L65-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CloudB.lean#L65-L126

import Definitions.hex_00.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_ProdMemHten
import Definitions.hex_ff.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LastNeZero
import Definitions.hex_86.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudB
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.restCloudLat_of (h1 : CloudOne) (hCO : CartanOnto) (hIso : CloudIsoP) : RestCloudLat := by sorry
