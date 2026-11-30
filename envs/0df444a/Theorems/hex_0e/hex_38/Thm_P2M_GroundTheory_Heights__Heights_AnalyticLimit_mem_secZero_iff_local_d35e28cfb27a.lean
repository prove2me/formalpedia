-- Prove2me | Theorems.hex_0e.hex_38.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mem_secZero_iff_local_d35e28cfb27a
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_mem_secZero_iff_local_d35e28cfb27a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:49.736926+00:00
-- url     : https://prove2.me/theorems/0e38bf79-7aef-5ea9-8cac-ccd88d0ce361
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit mem sec Zero iff local d35e28cfb27a: P2 M Ground Theory Heights  Heights Analytic Limit mem sec Zero iff local d35e28cfb27a
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit mem sec Zero iff local d35e28cfb27a construction uses the P2 M Ground Theory Heights  Heights Analytic Limit mem sec Zero iff local d35e28cfb27a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L50-L54

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_e9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC mInt MIntegrable logNormSec)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W} {L : LocPot W}
  {s : W → W → ℂ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_mem_secZero_iff_local_d35e28cfb27a (hs : IsSection A L s) {x y : W} (hy : y ∈ L.U x) :
    y ∈ secZero L s ↔ s x y = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«mem_secZero_iff_local» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_mem_secZero_iff_local_d35e28cfb27a
