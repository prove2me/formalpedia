-- Prove2me | Theorems.hex_0c.hex_af.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_leviJacquetRep
-- name    : GroundTheory.Automorphic.Parabolic.isSmooth_leviJacquetRep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:40.653143+00:00
-- url     : https://prove2.me/theorems/0caf9f26-65f7-5d67-b2ac-4b909b2223b8
-- title:
--   Parabolic: is Smooth levi Jacquet Rep
-- statement:
--   The Parabolic construction uses the is Smooth levi Jacquet Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L258-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L258-L273

import Mathlib
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa MeasureTheory Measure Topology Set ValuativeRel Measures GLnLocal
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem GroundTheory.Automorphic.Parabolic.isSmooth_leviJacquetRep (h : Refines β γ) {σ : Representation ℂ (levi F n β) W}
    (hσ : IsSmooth σ) : IsSmooth (leviJacquetRep h σ) := by sorry
