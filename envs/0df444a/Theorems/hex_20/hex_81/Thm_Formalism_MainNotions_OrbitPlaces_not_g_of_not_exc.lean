-- Prove2me | Theorems.hex_20.hex_81.Thm_Formalism_MainNotions_OrbitPlaces_not_g_of_not_exc
-- name    : Formalism.MainNotions.OrbitPlaces.not_g_of_not_exc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:56:23.958182+00:00
-- url     : https://prove2.me/theorems/2081d1bb-2530-5441-a3bc-90ef2d0a1ed2
-- title:
--   Orbit Places: not g of not exc
-- statement:
--   The Orbit Places construction uses the not g of not exc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L961-L968
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L961-L968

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

theorem Formalism.MainNotions.OrbitPlaces.not_g_of_not_exc {p : ℕ} (h : ¬ Exc D p) : p ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) := by sorry
