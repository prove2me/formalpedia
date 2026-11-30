-- Prove2me | Theorems.hex_3c.hex_6b.Thm_Formalism_MainNotions_OrbitPlaces_twoConstantBounds_of_one
-- name    : Formalism.MainNotions.OrbitPlaces.twoConstantBounds_of_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:06:27.450855+00:00
-- url     : https://prove2.me/theorems/3c6b084f-639b-5253-af1b-45dbd893f1b5
-- title:
--   Orbit Places: two Constant Bounds of one
-- statement:
--   The Orbit Places construction uses the two Constant Bounds of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L331-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L331-L331

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}

theorem Formalism.MainNotions.OrbitPlaces.twoConstantBounds_of_one {C : ℝ} (h : product_zeroth_first_parts.ExportAllConjugates C) : OrbitLetterBoundsAll C C := by sorry
