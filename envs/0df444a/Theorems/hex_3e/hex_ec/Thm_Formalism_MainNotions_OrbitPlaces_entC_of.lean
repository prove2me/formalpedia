-- Prove2me | Theorems.hex_3e.hex_ec.Thm_Formalism_MainNotions_OrbitPlaces_entC_of
-- name    : Formalism.MainNotions.OrbitPlaces.entC_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:32:58.263554+00:00
-- url     : https://prove2.me/theorems/3eecad67-f5af-5585-ba2b-531cbc914ea0
-- title:
--   Orbit Places: ent C of
-- statement:
--   The Orbit Places construction uses the ent C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1142-L1158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1142-L1158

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

theorem Formalism.MainNotions.OrbitPlaces.entC_of {X : Inst D L} {Dx : DivX D} {E : Ent D} {C6 C : ℝ}
    (ho : OrbitParityCond D) (hb : EvenConditionsAtC E Dx) (ha : OrbitsAddAtConjugate E) (hall : OrbitLetterBoundsAll C6 C) (hS : Shape D L X E) : EntriesAtC E Dx L C := by sorry
