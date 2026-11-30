-- Prove2me | solution 1 for OAI.SevenEighths.HeckeTheta.latticeL_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T22:41:44.652484+00:00
-- url     : https://prove2.me/submissions/14b19b8d-c622-478f-a580-8728527a9cd7

import Definitions.hex_fc.hex_83.Def_OAI_NumberTheory_DirichletL_EisensteinTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Definitions.hex_f5.hex_4e.Def_OAI_NumberTheory_DirichletL_Hecke_Theta
import Theorems.hex_9c.hex_29.Thm_OAI_SevenEighths_HeckeTheta_completed_differentiableAt
import Theorems.hex_e9.hex_01.Thm_OAI_SevenEighths_HeckeTheta_completed_differentiableAt_of_mean_zero

set_option autoImplicit false
open OAI
noncomputable section
open Filter Asymptotics Set MeasureTheory
open scoped Topology BigOperators
open OAI.SevenEighths OAI.SevenEighths.HeckeTheta
open EisensteinTheta
namespace OAI.SevenEighths.HeckeTheta
theorem _root_.solution {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ)
    {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 ∨ ∑ a, w a = 0) :
    DifferentiableAt ℂ (latticeL w) s := by
  have hΛ : DifferentiableAt ℂ (completed w) s := by
    rcases hs₁ with hs₁ | hw
    · exact completed_differentiableAt w hs₀ hs₁
    · exact completed_differentiableAt_of_mean_zero w hw hs₀
  exact (((differentiable_id.const_cpow (Or.inl
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt).mul
      (Complex.differentiable_one_div_Gamma s)).mul hΛ
end OAI.SevenEighths.HeckeTheta
