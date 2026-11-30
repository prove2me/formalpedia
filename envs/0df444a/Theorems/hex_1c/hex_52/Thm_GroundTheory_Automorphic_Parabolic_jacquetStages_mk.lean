-- Prove2me | Theorems.hex_1c.hex_52.Thm_GroundTheory_Automorphic_Parabolic_jacquetStages_mk
-- name    : GroundTheory.Automorphic.Parabolic.jacquetStages_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:19.971705+00:00
-- url     : https://prove2.me/theorems/1c521ac7-ad3a-5f77-8cbd-8bbf6f09474e
-- title:
--   Parabolic: jacquet Stages mk
-- statement:
--   The Parabolic construction uses the jacquet Stages mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L364-L366
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L364-L366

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
variable {β γ : Fin n → ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin n) F) V)

theorem GroundTheory.Automorphic.Parabolic.jacquetStages_mk (h : Refines β γ) (v : V) :
    jacquetStages π h (Representation.Coinvariants.mk _ (Representation.Coinvariants.mk _ v)) =
      Representation.Coinvariants.mk _ v := by sorry
