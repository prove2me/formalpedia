-- Prove2me | Theorems.hex_30.hex_d5.Thm_Formalism_MainNotions_OrbitPlaces_le_vAdd_of_norm_le
-- name    : Formalism.MainNotions.OrbitPlaces.le_vAdd_of_norm_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:17.165149+00:00
-- url     : https://prove2.me/theorems/30d534d3-98e5-5c8b-8d36-fd4e8a9a99b7
-- title:
--   Orbit Places: le v Add of norm le
-- statement:
--   The Orbit Places construction uses the le v Add of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1423-L1456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1423-L1456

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
variable (w : D.what₂.places.Pl) (iL : D.what₂.LL →+* ℂ_[D.what₂.places.resChar w])
  (hint : ∀ x, x ∈ intW D.what₂.places w ↔ ‖iL x‖ ≤ 1)
include hint

theorem Formalism.MainNotions.OrbitPlaces.le_vAdd_of_norm_le {b : D.what₂.LL} (hb : b ≠ 0) {B : ℝ}
    (h : ‖iL b‖ ≤ ((D.what₂.places.resChar w : ℕ) : ℝ) ^ (-B)) : ur D w B ≤ (vAdd (D.plEq w) b : ℝ) := by sorry
