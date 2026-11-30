-- Prove2me | solution 1 for DiscreteGroups.T1.Desc.TraceUniqueU3.trace_unique_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:05:25.990891+00:00
-- url     : https://prove2.me/submissions/ade642d5-fc47-47a8-9f8f-30948202b2ba

import Mathlib
import Definitions.hex_7f.hex_e6.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TraceUniqueMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.Desc DiscreteGroups.T1.Desc.TraceUniqueU3
open Matrix
namespace DiscreteGroups.T1.Desc.TraceUniqueU3
theorem _root_.solution {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ)
    (hg : ∀ A B, g (A * B) = g (B * A)) :
    ∃ c : ℂ, ∀ A, g A = c * A.trace := by
  classical
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Module.Dual ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    LinearMap.mk₂ ℂ (fun C A => (A * C).trace)
      (fun C C' A => by simp only [Matrix.mul_add, Matrix.trace_add])
      (fun c C A => by simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])
      (fun C A A' => by simp only [Matrix.add_mul, Matrix.trace_add])
      (fun c C A => by simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
  have hΦ : ∀ C A, Φ C A = (A * C).trace := fun _ _ => rfl
  have hinj : Function.Injective Φ := by
    intro C C' h
    rw [Matrix.ext_iff_trace_mul_left]
    intro X
    have h1 := LinearMap.congr_fun h X
    rw [hΦ, hΦ] at h1
    exact h1
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hinj
  obtain ⟨C, hC⟩ := hsurj g
  have hgC : ∀ A, g A = (A * C).trace := fun A => by rw [← hC, hΦ]
  have hcomm : ∀ B, B * C = C * B := by
    intro B
    rw [Matrix.ext_iff_trace_mul_left]
    intro A
    calc (A * (B * C)).trace = (A * B * C).trace := by rw [Matrix.mul_assoc]
      _ = g (A * B) := (hgC _).symm
      _ = g (B * A) := hg A B
      _ = (B * A * C).trace := hgC _
      _ = (A * C * B).trace := (Matrix.trace_mul_cycle A C B).symm
      _ = (A * (C * B)).trace := by rw [Matrix.mul_assoc]
  have hcen : C ∈ Subalgebra.center ℂ (Matrix (Fin n) (Fin n) ℂ) := by
    rw [Subalgebra.mem_center_iff]
    exact hcomm
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hcen)
  refine ⟨c, fun A => ?_⟩
  rw [hgC, ← hc, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, smul_eq_mul]
end DiscreteGroups.T1.Desc.TraceUniqueU3
