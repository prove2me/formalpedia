-- Prove2me | solution 1 for GlobalTheory.T.exists_rat_linear_param_blockDiag_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:10:45.988983+00:00
-- url     : https://prove2.me/submissions/fb7e3e13-4c47-46bc-a5ec-8c42421d244c

import Mathlib
import Definitions.hex_5e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatLinearParamBlockDiagKernel
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatLinearParamBlockDiagKernelStatement
import Theorems.hex_ed.hex_e8.Thm_GlobalTheory_ClassFin_exists_linExt_corner_proj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ), IsQGroup Γ → e * e = e → ∃ c : ι × ι → ι × ι → ℚ, (∀ X : Matrix ι ι ℂ, 1 + linExt c X ∈ Γ ∧ e.map (algebraMap ℚ ℂ) * linExt c X * (1 - e.map (algebraMap ℚ ℂ)) = linExt c X) ∧ ∀ ε : Matrix ι ι ℂ, 1 + ε ∈ Γ → e.map (algebraMap ℚ ℂ) * ε * (1 - e.map (algebraMap ℚ ℂ)) = ε → linExt c ε = ε := by
  first | exact @GlobalTheory.ClassFin.exists_linExt_corner_proj | exact GlobalTheory.ClassFin.exists_linExt_corner_proj | (intros; apply GlobalTheory.ClassFin.exists_linExt_corner_proj <;> assumption)
end _root_.GlobalTheory.T
