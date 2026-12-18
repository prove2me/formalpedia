-- Prove2me | solution 1 for CalibMechDesign.realizeFiniteDisclosure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:26:20.952861+00:00
-- url     : https://prove2.me/submissions/2d37242e-4a58-4f70-9518-a5b021717246

import Theorems.hex_dd.hex_1d.Thm_CalibMechDesign_finiteTwoStageMoments
import Theorems.hex_2b.hex_3a.Thm_CalibMechDesign_finiteExperimentDevice

open CalibMechDesign Finset

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Ω → Θ → ℝ)
    (C : Belief Ω → (Θ → A → ℝ) → Prop)
    (hC : IsClosed {z : Belief Ω × (Θ → Belief A) | C z.1 (fun t => (z.2 t).val)})
    (v : A → Θ → Ω → ℝ) (hv : TwoStageImplementableWith p f C v) :
    ∃ (n l : ℕ) (η : Fin l → ℝ) (π : Ω → Fin l → Fin n) (w : Fin n → ℝ)
      (μ : Fin n → Belief Ω) (r : Fin n → Θ → Belief A),
      η ∈ stdSimplex ℝ (Fin l) ∧ w ∈ stdSimplex ℝ (Fin n) ∧
      (∀ j, C (μ j) (fun t => (r j t).val)) ∧
      (∀ ω j, p ω * (∑ e, if π ω e = j then η e else 0) = w j * (μ j).val ω) ∧
      ∀ a t ω, v a t ω = p ω * f ω t * ∑ e, η e * (r (π ω e) t).val a := by
  classical
  obtain ⟨n,w,μ,r,hw,hr,hmean,hv⟩ := finiteTwoStageMoments p hp f C hC v hv
  let γ (ω : Ω) (j : Fin n) := if p ω = 0 then w j else (w j * (μ j).val ω) / p ω
  have hγ (ω) : γ ω ∈ stdSimplex ℝ _ := by
    by_cases hz : p ω = 0
    · simpa [γ,hz] using hw
    · refine ⟨fun j => by simpa [γ,hz] using div_nonneg (mul_nonneg (hw.1 j) ((μ j).property.1 ω)) (hp.1 ω), ?_⟩
      simp [γ,hz,← sum_div,hmean]
  have hm (ω j) : p ω * γ ω j = w j * (μ j).val ω := by
    by_cases hz : p ω = 0
    · rw [hz,zero_mul]
      apply le_antisymm (mul_nonneg (hw.1 _) ((μ j).property.1 _))
      calc
        _ ≤ ∑ k, w k * (μ k).val ω := single_le_sum (fun k _ => mul_nonneg (hw.1 _) ((μ k).property.1 _)) (mem_univ j)
        _ = 0 := (hmean ω).trans hz
    · simp [γ,hz]; field_simp
  obtain ⟨l,η,π,hη,hπ⟩ := finiteExperimentDevice γ hγ
  refine ⟨n,l,η,π,w,μ,r,hη,hw,hr,fun ω j => (congrArg (p ω * ·) (hπ ω j)).trans (hm ω j),?_⟩
  intro a t ω
  rw [hv]
  have h (j) : w j * ((μ j).val ω * (r j t).val a) =
      p ω * ∑ e, if π ω e = j then η e * (r j t).val a else 0 := by
    rw [← mul_assoc,← hm,← hπ ω j,mul_assoc,Finset.sum_mul]
    simp [ite_mul]
  simp_rw [h]
  rw [← mul_sum,sum_comm (f := fun j e => if π ω e = j then η e * (r j t).val a else 0)]
  simp; ring
