-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:00:04.487024+00:00
-- url     : https://prove2.me/submissions/c6c0d9b8-4562-4b00-b896-3b068f83d445

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic in
theorem solution (n : ℕ) [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ)
    (hx : x ∈ stdSimplex ℝ (Fin n)) (hy : y ∈ stdSimplex ℝ (Fin n)) :
    let N : Inst := { I := Fin 2, P := fun _ => Fin n, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun z ip =>
      if ip.1 = 0 then ∑ l, A ip.2 l * z ⟨1, l⟩ else ∑ k, z ⟨0, k⟩ * B k ip.2
    N.IsWardrop τ (fun ip => if ip.1 = 0 then x ip.2 else y ip.2) ↔
      (∀ x' ∈ stdSimplex ℝ (Fin n), x ⬝ᵥ (A.mulVec y) ≤ x' ⬝ᵥ (A.mulVec y)) ∧
      (∀ y' ∈ stdSimplex ℝ (Fin n), (Matrix.vecMul x B) ⬝ᵥ y ≤ (Matrix.vecMul x B) ⬝ᵥ y') := by
  intro N τ
  -- the flow of a strategy profile
  let F : (Fin n → ℝ) → (Fin n → ℝ) → N.Flow := fun u v ip => if ip.1 = 0 then u ip.2 else v ip.2
  have f10 : (1 : Fin 2) ≠ 0 := by decide
  have hfeas : ∀ u v, u ∈ stdSimplex ℝ (Fin n) → v ∈ stdSimplex ℝ (Fin n) → F u v ∈ N.feasible := by
    intro u v hu hv
    refine ⟨?_, ?_⟩
    · rintro ⟨i, k⟩
      simp only [F]
      split_ifs
      · exact hu.1 k
      · exact hv.1 k
    · intro i
      fin_cases i
      · simpa [F, N] using hu.2
      · simpa [F, N, f10] using hv.2
  have hfeas' : ∀ z ∈ N.feasible, ∃ u v, u ∈ stdSimplex ℝ (Fin n) ∧ v ∈ stdSimplex ℝ (Fin n) ∧
      z = F u v := by
    intro z hz
    refine ⟨fun k => z ⟨0, k⟩, fun k => z ⟨1, k⟩, ⟨fun k => hz.1 _, ?_⟩, ⟨fun k => hz.1 _, ?_⟩, ?_⟩
    · simpa [N] using hz.2 0
    · simpa [N] using hz.2 1
    · funext ⟨i, k⟩
      fin_cases i
      · simp [F]
      · simp [F, f10]
  -- the VI pairing for profiles
  have key : ∀ u v, ∑ ip, τ (F x y) ip * (F u v ip - F x y ip) =
      (u - x) ⬝ᵥ (A.mulVec y) + (Matrix.vecMul x B) ⬝ᵥ (v - y) := by
    intro u v
    rw [Fintype.sum_sigma, Fin.sum_univ_two]
    simp only [τ, F, f10, if_true, if_false, dotProduct, Matrix.mulVec, Matrix.vecMul,
      Pi.sub_apply]
    congr 1 <;> (try (apply Finset.sum_congr rfl; intro k _; ring))
  have hxy := hfeas x y hx hy
  show N.IsWardrop τ (F x y) ↔ _
  rw [lemma_3_1 N τ (F x y) hxy]
  constructor
  · intro h
    refine ⟨fun x' hx' => ?_, fun y' hy' => ?_⟩
    · have := h _ (hfeas x' y hx' hy)
      rw [key, sub_self, dotProduct_zero, add_zero, sub_dotProduct] at this
      linarith
    · have := h _ (hfeas x y' hx hy')
      rw [key, sub_self, zero_dotProduct, zero_add, dotProduct_sub] at this
      linarith
  · rintro ⟨h1, h2⟩ z hz
    obtain ⟨u, v, hu, hv, rfl⟩ := hfeas' z hz
    rw [key, sub_dotProduct, dotProduct_sub]
    linarith [h1 u hu, h2 v hv]
