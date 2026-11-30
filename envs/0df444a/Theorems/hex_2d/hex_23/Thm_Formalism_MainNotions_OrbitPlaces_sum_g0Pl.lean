-- Prove2me | Theorems.hex_2d.hex_23.Thm_Formalism_MainNotions_OrbitPlaces_sum_g0Pl
-- name    : Formalism.MainNotions.OrbitPlaces.sum_g0Pl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:37.153448+00:00
-- url     : https://prove2.me/theorems/2d235a8e-4ba9-570d-a604-a4090b09a592
-- title:
--   Orbit Places: sum g0 Pl
-- statement:
--   The Orbit Places construction uses the sum g0 Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1259-L1276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1259-L1276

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

theorem Formalism.MainNotions.OrbitPlaces.sum_g0Pl (X : Inst D L) (K : Consts) (p j : ℕ) :
    ∑ r ∈ repsPl X p, g0Pl X K p j r = ∑ t0 ∈ reps X p, max (g0 X K (aL L) (bL L) p j t0) 0 := by sorry
