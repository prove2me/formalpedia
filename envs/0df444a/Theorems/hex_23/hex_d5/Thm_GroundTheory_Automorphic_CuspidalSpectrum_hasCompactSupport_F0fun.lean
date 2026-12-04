-- Prove2me | Theorems.hex_23.hex_d5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_hasCompactSupport_F0fun
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.hasCompactSupport_F0fun
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:51:10.40549+00:00
-- url     : https://prove2.me/theorems/23d5ad1c-6c3e-5c7d-8de8-45b47780052a
-- title:
--   Cuspidal Spectrum: has Compact Support F0fun
-- statement:
--   The Cuspidal Spectrum construction uses the has Compact Support F0fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L414-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L414-L442

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Subgroup (AdelicGLn.integralFiniteGL K n))
  (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))

theorem GroundTheory.Automorphic.CuspidalSpectrum.hasCompactSupport_F0fun (hn : 0 < n) {κ : archGroup K n → ℂ} (hκc : HasCompactSupport κ) :
    HasCompactSupport (F0fun U hU κ) := by sorry
