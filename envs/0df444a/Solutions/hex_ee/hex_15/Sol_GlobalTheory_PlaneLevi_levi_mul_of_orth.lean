-- Prove2me | solution 1 for GlobalTheory.PlaneLevi.levi_mul_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:09:49.814242+00:00
-- url     : https://prove2.me/submissions/0b48d47d-7012-4819-8c1f-e4ec7afbbfe6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLevi
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable (x y : Fin n → E)
variable {x y}

theorem solution {n₁ : ℕ} (ι : Matrix (Fin n) (Fin n₁) E) (ho : ∀ u, form σ J (ι *ᵥ u) x = 0 ∧ form σ J (ι *ᵥ u) y = 0)
    (s : E) : levi σ J x y s * ι = ι := by
  have hlmv : ∀ v : Fin n → E,
      levi σ J x y s *ᵥ v = v + ((s - 1) * form σ J v y) • x + ((s⁻¹ - 1) * form σ J v x) • y := by
    intro v
    simp only [levi, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum]
    have h1 : ∀ w : Fin n → E, ∑ k : Fin n, x i * w k * v k = (∑ k : Fin n, v k * w k) * x i := by
      intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∀ w : Fin n → E, ∑ k : Fin n, y i * w k * v k = (∑ k : Fin n, v k * w k) * y i := by
      intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    simp only [← Finset.mul_sum]
    rw [h1, h2]
    ring
  ext i j
  have h1 := congr_fun (show (levi σ J x y s * ι) *ᵥ Pi.single j 1 = ι *ᵥ Pi.single j 1 by
    rw [← Matrix.mulVec_mulVec, hlmv, (ho _).1, (ho _).2]
    simp) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
