-- Prove2me | solution 1 for GoodQLTC.lemma_9_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:29:37.376878+00:00
-- url     : https://prove2.me/submissions/7f1fbd7c-9aa2-4308-a682-daadbb5250c9

import Mathlib
import Definitions.hex_33.hex_24.Def_GoodQLTC_cobdMat

open GoodQLTC

namespace P2M_f7efd753

open Classical in
lemma bw_add {B : Type} [Fintype B] {d : B → ℕ} {F : Type} [Field F]
    (x y : (Σ b : B, Fin (d b)) → F) :
    blockWeight (x + y) ≤ blockWeight x + blockWeight y := by
  unfold blockWeight
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hb ⊢
  obtain ⟨a, ha⟩ := hb
  by_contra h
  push_neg at h
  apply ha
  simp [h.1 a, h.2 a]

open Classical in
lemma bw_neg {B : Type} [Fintype B] {d : B → ℕ} {F : Type} [Field F]
    (x : (Σ b : B, Fin (d b)) → F) :
    blockWeight (-x) = blockWeight x := by
  unfold blockWeight
  congr 1
  ext b
  simp

lemma bw_sub {B : Type} [Fintype B] {d : B → ℕ} {F : Type} [Field F]
    (x y : (Σ b : B, Fin (d b)) → F) :
    blockWeight (x - y) ≤ blockWeight x + blockWeight y := by
  rw [sub_eq_add_neg]
  calc _ ≤ blockWeight x + blockWeight (-y) := bw_add _ _
    _ = _ := by rw [bw_neg]

lemma arith (M α w u v : ℝ) (hM : 0 < M) (hα : 0 < α) (hv : v ≤ M * w + M * u)
    (hu : α * u ≤ M * w) : 1 / (M ^ 2 / α + M) * v ≤ w := by
  have hK : 0 < M ^ 2 / α + M := by positivity
  have hu' : u ≤ M * w / α := by
    rw [le_div_iff₀ hα]; linarith [mul_comm α u]
  have hMu : M * u ≤ M * (M * w / α) := mul_le_mul_of_nonneg_left hu' hM.le
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
  have hexp : w * (M ^ 2 / α + M) = M * (M * w / α) + M * w := by ring
  rw [hexp]
  linarith

end P2M_f7efd753

open P2M_f7efd753

theorem solution {F : Type} [Field F]
    {B₀ B₁ B₂ A₀ A₁ A₂ : Type} [Fintype B₀] [Fintype B₁] [Fintype B₂]
    [Fintype A₀] [Fintype A₁] [Fintype A₂]
    {c₀ : B₀ → ℕ} {c₁ : B₁ → ℕ} {c₂ : B₂ → ℕ} {e₀ : A₀ → ℕ} {e₁ : A₁ → ℕ} {e₂ : A₂ → ℕ}
    (dC₀ : ((Σ b, Fin (c₀ b)) → F) →ₗ[F] ((Σ b, Fin (c₁ b)) → F))
    (dC₁ : ((Σ b, Fin (c₁ b)) → F) →ₗ[F] ((Σ b, Fin (c₂ b)) → F))
    (dD₀ : ((Σ a, Fin (e₀ a)) → F) →ₗ[F] ((Σ a, Fin (e₁ a)) → F))
    (dD₁ : ((Σ a, Fin (e₁ a)) → F) →ₗ[F] ((Σ a, Fin (e₂ a)) → F))
    (hC : dC₁ ∘ₗ dC₀ = 0) (hD : dD₁ ∘ₗ dD₀ = 0)
    (ϕ₀ : ((Σ b, Fin (c₀ b)) → F) →ₗ[F] ((Σ a, Fin (e₀ a)) → F))
    (ϕ₁ : ((Σ b, Fin (c₁ b)) → F) →ₗ[F] ((Σ a, Fin (e₁ a)) → F))
    (ϕ₂ : ((Σ b, Fin (c₂ b)) → F) →ₗ[F] ((Σ a, Fin (e₂ a)) → F))
    (ψ₀ : ((Σ a, Fin (e₀ a)) → F) →ₗ[F] ((Σ b, Fin (c₀ b)) → F))
    (ψ₁ : ((Σ a, Fin (e₁ a)) → F) →ₗ[F] ((Σ b, Fin (c₁ b)) → F))
    (ψ₂ : ((Σ a, Fin (e₂ a)) → F) →ₗ[F] ((Σ b, Fin (c₂ b)) → F))
    (h₁ : ((Σ b, Fin (c₁ b)) → F) →ₗ[F] ((Σ b, Fin (c₀ b)) → F))
    (h₂ : ((Σ b, Fin (c₂ b)) → F) →ₗ[F] ((Σ b, Fin (c₁ b)) → F))
    (hϕ₀ : dD₀ ∘ₗ ϕ₀ = ϕ₁ ∘ₗ dC₀) (hϕ₁ : dD₁ ∘ₗ ϕ₁ = ϕ₂ ∘ₗ dC₁)
    (hψ₀ : dC₀ ∘ₗ ψ₀ = ψ₁ ∘ₗ dD₀) (hψ₁ : dC₁ ∘ₗ ψ₁ = ψ₂ ∘ₗ dD₁)
    (hhom : ψ₁ ∘ₗ ϕ₁ + LinearMap.id = dC₀ ∘ₗ h₁ + h₂ ∘ₗ dC₁)
    (M : ℝ) (hM : 1 ≤ M)
    (nϕ₀ : ∀ x, (blockWeight (ϕ₀ x) : ℝ) ≤ M * blockWeight x)
    (nϕ₁ : ∀ x, (blockWeight (ϕ₁ x) : ℝ) ≤ M * blockWeight x)
    (nϕ₂ : ∀ x, (blockWeight (ϕ₂ x) : ℝ) ≤ M * blockWeight x)
    (nψ₀ : ∀ y, (blockWeight (ψ₀ y) : ℝ) ≤ M * blockWeight y)
    (nψ₁ : ∀ y, (blockWeight (ψ₁ y) : ℝ) ≤ M * blockWeight y)
    (nψ₂ : ∀ y, (blockWeight (ψ₂ y) : ℝ) ≤ M * blockWeight y)
    (nh₁ : ∀ x, (blockWeight (h₁ x) : ℝ) ≤ M * blockWeight x)
    (nh₂ : ∀ x, (blockWeight (h₂ x) : ℝ) ≤ M * blockWeight x) :
    (∀ d₀ : ℝ, (∀ y, dD₁ y = 0 → y ∉ LinearMap.range dD₀ → d₀ ≤ blockWeight y) →
      ∀ x, dC₁ x = 0 → x ∉ LinearMap.range dC₀ → d₀ / M ≤ blockWeight x) ∧
    (∀ α : ℝ, 0 < α →
      (∀ y, ∃ y', dD₁ y' = 0 ∧ α * (blockWeight (y - y') : ℝ) ≤ blockWeight (dD₁ y)) →
      ∀ x, ∃ x', dC₁ x' = 0 ∧
        (1 / (M ^ 2 / α + M)) * (blockWeight (x - x') : ℝ) ≤ blockWeight (dC₁ x)) := by
  have hMpos : (0 : ℝ) < M := by linarith
  -- the homotopy identity at a point
  have hom_x : ∀ x, ψ₁ (ϕ₁ x) + x = dC₀ (h₁ x) + h₂ (dC₁ x) := by
    intro x
    have e1 := LinearMap.congr_fun hhom x
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] using e1
  refine ⟨?_, ?_⟩
  · intro d₀ hd x hx hxr
    have hy : dD₁ (ϕ₁ x) = 0 := by
      have e := LinearMap.congr_fun hϕ₁ x
      simp only [LinearMap.comp_apply] at e
      rw [e, hx, map_zero]
    have hyr : ϕ₁ x ∉ LinearMap.range dD₀ := by
      intro hmem
      obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hmem
      apply hxr
      refine LinearMap.mem_range.mpr ⟨h₁ x - ψ₀ z, ?_⟩
      have e1 := hom_x x
      have e2 := LinearMap.congr_fun hψ₀ z
      simp only [LinearMap.comp_apply] at e2
      rw [hx, map_zero, add_zero] at e1
      rw [map_sub, e2, hz, ← e1]
      abel
    have h1 := hd (ϕ₁ x) hy hyr
    have h2 := nϕ₁ x
    rw [div_le_iff₀ hMpos]
    linarith [mul_comm M (blockWeight x : ℝ)]
  · intro α hα hD' x
    obtain ⟨y', hy'0, hy'⟩ := hD' (ϕ₁ x)
    refine ⟨dC₀ (h₁ x) - ψ₁ y', ?_, ?_⟩
    · rw [map_sub]
      have e1 := LinearMap.congr_fun hC (h₁ x)
      have e2 := LinearMap.congr_fun hψ₁ y'
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e1 e2
      rw [e1, e2, hy'0, map_zero, sub_zero]
    · have e1 := hom_x x
      have hxeq : x = dC₀ (h₁ x) + h₂ (dC₁ x) - ψ₁ (ϕ₁ x) := by
        rw [← e1]; abel
      have key : x - (dC₀ (h₁ x) - ψ₁ y') = h₂ (dC₁ x) - ψ₁ (ϕ₁ x - y') := by
        calc x - (dC₀ (h₁ x) - ψ₁ y')
            = (dC₀ (h₁ x) + h₂ (dC₁ x) - ψ₁ (ϕ₁ x)) - (dC₀ (h₁ x) - ψ₁ y') := by
              rw [← hxeq]
          _ = h₂ (dC₁ x) - ψ₁ (ϕ₁ x - y') := by
              rw [map_sub]; abel
      rw [key]
      have hv : (blockWeight (h₂ (dC₁ x) - ψ₁ (ϕ₁ x - y')) : ℝ) ≤
          M * (blockWeight (dC₁ x) : ℝ) + M * (blockWeight (ϕ₁ x - y') : ℝ) := by
        have t1 : (blockWeight (h₂ (dC₁ x) - ψ₁ (ϕ₁ x - y')) : ℝ) ≤
            (blockWeight (h₂ (dC₁ x)) : ℝ) + (blockWeight (ψ₁ (ϕ₁ x - y')) : ℝ) := by
          exact_mod_cast bw_sub _ _
        have t2 := nh₂ (dC₁ x)
        have t3 := nψ₁ (ϕ₁ x - y')
        linarith
      have hdy : (blockWeight (dD₁ (ϕ₁ x)) : ℝ) ≤ M * (blockWeight (dC₁ x) : ℝ) := by
        have e := LinearMap.congr_fun hϕ₁ x
        simp only [LinearMap.comp_apply] at e
        rw [e]
        exact nϕ₂ (dC₁ x)
      exact arith M α _ _ _ hMpos hα hv (le_trans hy' hdy)
