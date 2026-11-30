-- Prove2me | Theorems.hex_34.hex_fd.Thm_Formalism_MainNotions_OrbitPlaces_norm_le_iff
-- name    : Formalism.MainNotions.OrbitPlaces.norm_le_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:56:27.815606+00:00
-- url     : https://prove2.me/theorems/34fdcced-2209-5421-94c5-cc65a6b3de3c
-- title:
--   Orbit Places: norm le iff
-- statement:
--   The Orbit Places construction uses the norm le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1402-L1408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean#L1402-L1408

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

theorem Formalism.MainNotions.OrbitPlaces.norm_le_iff {X Y : D.what₂.LL} (hX : X ≠ 0) (hY : Y ≠ 0) :
    ‖iL X‖ ≤ ‖iL Y‖ ↔ vAdd (D.plEq w) Y ≤ vAdd (D.plEq w) X := by sorry
