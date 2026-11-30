-- Prove2me | Theorems.hex_08.hex_44.Thm_GroundTheory_Automorphic_Parabolic_jacquetStagesInv_mk
-- name    : GroundTheory.Automorphic.Parabolic.jacquetStagesInv_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:18.600554+00:00
-- url     : https://prove2.me/theorems/08442db0-0a25-54e1-98a7-d8bf1e1a9661
-- title:
--   Parabolic: jacquet Stages Inv mk
-- statement:
--   The Parabolic construction uses the jacquet Stages Inv mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L337-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/LeviStagesJacquet.lean#L337-L339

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

theorem GroundTheory.Automorphic.Parabolic.jacquetStagesInv_mk (h : Refines β γ) (v : V) :
    jacquetStagesInv π h (Representation.Coinvariants.mk _ v) =
      Representation.Coinvariants.mk _ (Representation.Coinvariants.mk _ v) := by sorry
