-- Prove2me | solution 1 for GlobalTheory.SteepMult.CasDom.formT_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:27:01.454904+00:00
-- url     : https://prove2.me/submissions/1ce015a2-6771-4599-be2e-df1609963547

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
import Theorems.hex_e2.hex_02.Thm_GlobalTheory_SteepMult_formT_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (k : ℕ) {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (hU : IsUnitary actW B) (Ψ : (Fin k → NC R S) → W) : 0 ≤ (formT k B Ψ Ψ).re := by
  rw [formT_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun g _ => ?_
  by_cases h : Ψ g = 0
  · simp [h]
  · exact (hU.2.1 _ h).le
