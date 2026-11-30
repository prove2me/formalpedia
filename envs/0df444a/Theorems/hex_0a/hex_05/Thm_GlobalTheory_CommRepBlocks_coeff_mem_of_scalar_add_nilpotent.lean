-- Prove2me | Theorems.hex_0a.hex_05.Thm_GlobalTheory_CommRepBlocks_coeff_mem_of_scalar_add_nilpotent
-- name    : GlobalTheory.CommRepBlocks.coeff_mem_of_scalar_add_nilpotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:01:19.097633+00:00
-- url     : https://prove2.me/theorems/0a05e33d-7f3b-41fd-ae22-69644b7c9b8d
-- title:
--   Comm Rep Blocks: coeff mem of scalar add nilpotent
-- statement:
--   The Comm Rep Blocks construction uses the coeff mem of scalar add nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoefficientsMem.lean#L14-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMatrixCoefficientsMem.lean#L14-L54

import Mathlib
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CommRepBlocks
open Module Matrix
variable {G : Type} [CommGroup G] [TopologicalSpace G] (H : Set G) (S : Submodule ℂ (G → ℂ))

theorem GlobalTheory.CommRepBlocks.coeff_mem_of_scalar_add_nilpotent (hS : BlockHyp H S) {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (T : G →* Module.End ℂ V) (χ : G → ℂ)
    (hnil : ∀ s, IsNilpotent (T s - algebraMap ℂ (Module.End ℂ V) (χ s)))
    (hH : ∀ γ ∈ H, T γ = 1)
    (hc : ∀ (φ : Module.Dual ℂ V) v, Continuous fun s => φ (T s v))
    (φ : Module.Dual ℂ V) (v : V) : (fun s => φ (T s v)) ∈ S := by sorry
