-- Prove2me | Theorems.hex_03.hex_ac.Thm_GlobalTheory_ExpAtTypePrimes_vAdd_of_notMem
-- name    : GlobalTheory.ExpAtTypePrimes.vAdd_of_notMem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:56.332621+00:00
-- url     : https://prove2.me/theorems/03ac0ca6-31b3-5b0c-b51a-df14ec82fd16
-- title:
--   Exp At Type Primes: v Add of not Mem
-- statement:
--   The Exp At Type Primes construction uses the v Add of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodBoundIff.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PeriodBoundIff.lean#L40-L45

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_4d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodBoundIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.ExpAtTypePrimes.vAdd_of_notMem {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K}
    (ha : a ∉ w.asIdeal) : vAdd w (algebraMap (𝓞 K) K a) = 0 := by sorry
