-- Prove2me | Theorems.hex_25.hex_af.Thm_GlobalTheory_ExpAtTypePrimes_perGe_mono
-- name    : GlobalTheory.ExpAtTypePrimes.perGe_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:54.792283+00:00
-- url     : https://prove2.me/theorems/25af05c5-8916-54f2-93a7-9f4018ff5d46
-- title:
--   Exp At Type Primes: per Ge mono
-- statement:
--   The Exp At Type Primes construction uses the per Ge mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodBoundIff.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodBoundIff.lean#L35-L38

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpAtTypePrimes
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds

theorem GlobalTheory.ExpAtTypePrimes.perGe_mono {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl} {φ : (D.div.Nu u).V}
    {F : D.what₂.Amb μ} {s s' : ℝ} (hs : s' ≤ s) (h : PerGe_vw D u μ w φ F s) : PerGe_vw D u μ w φ F s' := by sorry
