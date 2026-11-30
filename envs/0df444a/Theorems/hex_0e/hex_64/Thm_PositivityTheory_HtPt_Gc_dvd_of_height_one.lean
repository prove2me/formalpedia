-- Prove2me | Theorems.hex_0e.hex_64.Thm_PositivityTheory_HtPt_Gc_dvd_of_height_one
-- name    : PositivityTheory.HtPt.Gc.dvd_of_height_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:43:37.977017+00:00
-- url     : https://prove2.me/theorems/0e646306-085a-5e16-b98e-f65dec0a9069
-- title:
--   Gc: dvd of height one
-- statement:
--   The Gc construction uses the dvd of height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GcIncl.lean#L98-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GcIncl.lean#L98-L115

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_00.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PLatticesAgree
import Definitions.hex_33.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PHeightOneIntersection
import Definitions.hex_71.hex_9d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gc

theorem PositivityTheory.HtPt.Gc.dvd_of_height_one {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] {a t : A} (ha : a ≠ 0)
    (h : ∀ q : Ideal A, q.IsPrime → q.height = 1 → ∃ s : A, s ∉ q ∧ a ∣ s * t) : a ∣ t := by sorry
