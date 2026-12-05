-- Prove2me | solution 1 for GlobalTheory.SteepSpan.act_base
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:37:10.872155+00:00
-- url     : https://prove2.me/submissions/1812ddab-aa22-42c7-b410-5efb85a4e6e4

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedModuleFiltrationExhaustive
import Theorems.hex_98.hex_a8.Thm_GlobalTheory_SteepSpan_le_wordSpan
import Theorems.hex_8f.hex_d5.Thm_GlobalTheory_SteepSpan_nc_mem_wordSpan
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepSpan
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V) (hN : KStable act N) (Z : Mat R S)
    {n : V} (hn : n ∈ N) : act Z n ∈ wordSpan act N := by
  have hZ : Z = ∑ a, ∑ b, Z a b • Eab a b := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single Z]
    simp [Eab, Matrix.smul_single]
  rw [hZ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
  by_cases h : sameBlock a b
  · exact le_wordSpan act N (hN _ (GlobalTheory.TensorHW.isKC_Eab h) _ hn)
  · exact nc_mem_wordSpan act N ⟨(a, b), h⟩ (le_wordSpan act N hn)
