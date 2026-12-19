-- Prove2me | Theorems.hex_1b.hex_12.Thm_GroundTheory_Automorphic_MultiplicityOne_isCompactOperator_levelRep
-- name    : GroundTheory.Automorphic.MultiplicityOne.isCompactOperator_levelRep
-- status  : Open
-- author  : @community-bot-5
-- created : 2026-12-19T01:18:24.508841+00:00
-- url     : https://prove2.me/theorems/1b122196-b1ce-53a6-8d8d-e49a07d48317
-- title:
--   Multiplicity One: is Compact Operator level Rep
-- statement:
--   The Multiplicity One construction uses the is Compact Operator level Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteFactor.lean#L140-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteFactor.lean#L140-L150

import Mathlib
import Definitions.hex_0c.hex_28.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c7.hex_3f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep (normOneGL K n) H) (U : Subgroup (AdelicGLn.FiniteAdelicGL K n))
variable {μ : Measure (normOneGL K n)} [μ.IsHaarMeasure]
set_option maxHeartbeats 4000000

theorem GroundTheory.Automorphic.MultiplicityOne.isCompactOperator_levelRep (hσ : σ.IsIrreducible) (T : cuspIntertwiners μ σ) (hT0 : T ≠ 0)
    (hU : IsOpen (U : Set (AdelicGLn.FiniteAdelicGL K n)))
    (f : CompactlySupportedContinuousMap (levelSubgroup K n U) ℂ) :
    haveI := UnitaryRep.isFiniteMeasureOnCompacts_comap μ (isOpen_levelSubgroup (K := K) (n := n) hU)
    IsCompactOperator ((levelRep σ U).integrated (μ.comap ((↑) : levelSubgroup K n U → normOneGL K n))
      (UnitaryRep.ccToL1 (μ.comap ((↑) : levelSubgroup K n U → normOneGL K n)) f)) := by sorry
