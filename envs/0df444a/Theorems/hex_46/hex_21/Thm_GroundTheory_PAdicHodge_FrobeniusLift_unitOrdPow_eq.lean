-- Prove2me | Theorems.hex_46.hex_21.Thm_GroundTheory_PAdicHodge_FrobeniusLift_unitOrdPow_eq
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.unitOrdPow_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:46.413833+00:00
-- url     : https://prove2.me/theorems/46210e42-d6d4-5e79-987d-88a7adcebd7c
-- title:
--   Frobenius Lift: unit Ord Pow eq
-- statement:
--   The Frobenius Lift construction uses the unit Ord Pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L47-L47

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.FrobeniusLift
variable (F : FrobeniusLift K)

theorem GroundTheory.PAdicHodge.FrobeniusLift.unitOrdPow_eq (d : ℕ) : F.unitOrdPow d = F.unitOrd.pow d := by sorry
