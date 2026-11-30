-- Prove2me | Theorems.hex_35.hex_a6.Thm_GlobalTheory_finrank_iSup_joint_eigen_eq
-- name    : GlobalTheory.finrank_iSup_joint_eigen_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:47:41.034844+00:00
-- url     : https://prove2.me/theorems/35a6488f-e073-5696-a4ee-785c6f11663b
-- title:
--   Global Theory: finrank i Sup joint eigen eq
-- statement:
--   The Global Theory construction uses the finrank i Sup joint eigen eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankISupEqOfISupIndep.lean#L56-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankISupEqOfISupIndep.lean#L56-L97

import Mathlib
import Definitions.hex_e7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankISupEqOfISupIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.finrank_iSup_joint_eigen_eq : ∀ {E W I C : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (h : I → Module.End ℂ E) (h' : I → Module.End ℂ W) (U : C → Submodule ℂ E) (U' : C → Submodule ℂ W) (lab : C → I → ℂ), (∀ c, ∀ x ∈ U c, ∀ i, h i x = lab c i • x) → (∀ c, ∀ x ∈ U' c, ∀ i, h' i x = lab c i • x) → (∀ c c', lab c = lab c' → U c = U c' ∧ U' c = U' c') → (∀ c, Module.finrank ℂ (U c) = Module.finrank ℂ (U' c)) → ∀ S : C → Prop, Module.finrank ℂ (⨆ (c : C) (_ : S c), U c : Submodule ℂ E) = Module.finrank ℂ (⨆ (c : C) (_ : S c), U' c : Submodule ℂ W) := by sorry
