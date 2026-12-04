-- Prove2me | Theorems.hex_2d.hex_b8.Thm_GroundTheory_Automorphic_CuspidalSpectrum_detModule_finEmb
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.detModule_finEmb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:49:58.943493+00:00
-- url     : https://prove2.me/theorems/2db84807-3eae-545a-a248-7c398590c6ae
-- title:
--   Cuspidal Spectrum: det Module fin Emb
-- statement:
--   The Cuspidal Spectrum construction uses the det Module fin Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L93-L95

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.detModule_finEmb {h : AdelicGLn.FiniteAdelicGL K n} (hh : h ∈ AdelicGLn.integralFiniteGL K n) :
    detModule K n (finEmb K n h) = 1 := by sorry
