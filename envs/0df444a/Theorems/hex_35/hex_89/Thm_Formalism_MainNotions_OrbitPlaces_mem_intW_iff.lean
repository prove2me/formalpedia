-- Prove2me | Theorems.hex_35.hex_89.Thm_Formalism_MainNotions_OrbitPlaces_mem_intW_iff
-- name    : Formalism.MainNotions.OrbitPlaces.mem_intW_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:31.576201+00:00
-- url     : https://prove2.me/theorems/35894122-7ca8-5ce2-9c2a-e6536171c59f
-- title:
--   Orbit Places: mem int W iff
-- statement:
--   The Orbit Places construction uses the mem int W iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1391-L1394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1391-L1394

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
variable {Dx : DivX D} {T : TwForms D}

theorem Formalism.MainNotions.OrbitPlaces.mem_intW_iff (w : D.what₂.places.Pl) {a : D.what₂.LL} (ha : a ≠ 0) :
    a ∈ intW D.what₂.places w ↔ 0 ≤ vAdd (D.plEq w) a := by sorry
