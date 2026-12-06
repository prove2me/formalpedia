-- Prove2me | solution 2 for GlobalTheory.WeakHolFamily.norm_div_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:46:36.052541+00:00
-- url     : https://prove2.me/submissions/bd19c2be-6952-444f-b19b-cc9de74d208c

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_86.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordHolomorphicAndUniform
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WeakHolFamily
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.WeakHolFamily
theorem _root_.solution {h : ℕ → ℝ} (h1 : ∀ n, 1 ≤ h n) {y : ℕ → ℂ} {B : ℝ} {N : ℕ}
    (hy : ∀ n, ‖y n‖ ≤ B * h n ^ N) (n : ℕ) :
    ‖y n * ((h n ^ n : ℝ) : ℂ)⁻¹‖ ≤ B * (1 + ∑ k ∈ Finset.range N, h k ^ N) := by
  have hp : ∀ k m, 1 ≤ h k ^ m := fun k m => one_le_pow₀ (h1 k)
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hy 0)) (by linarith [hp 0 N])
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith [hp n n]),
    ← div_eq_mul_inv, div_le_iff₀ (by linarith [hp n n])]
  refine (hy n).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  have hs : 0 ≤ ∑ k ∈ Finset.range N, h k ^ N := Finset.sum_nonneg fun k _ => by linarith [hp k N]
  rcases le_or_gt N n with hn | hn
  · have : h n ^ N ≤ h n ^ n := pow_le_pow_right₀ (h1 n) hn
    nlinarith [hp n n]
  · have h3 : h n ^ N ≤ ∑ k ∈ Finset.range N, h k ^ N :=
      Finset.single_le_sum (f := fun k => h k ^ N) (fun k _ => by linarith [hp k N]) (Finset.mem_range.2 hn)
    nlinarith [hp n n, hp n N]
end GlobalTheory.WeakHolFamily
