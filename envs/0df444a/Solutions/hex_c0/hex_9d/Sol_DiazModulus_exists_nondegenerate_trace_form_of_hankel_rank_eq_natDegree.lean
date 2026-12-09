-- Prove2me | solution 1 for DiazModulus.exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:12.656835+00:00
-- url     : https://prove2.me/submissions/a6210178-d7a3-40b7-a02c-6fb25ea1e93b

import Mathlib

open Polynomial

namespace DiazModulus

theorem exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree_aux_lift {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0)
    (x : AdjoinRoot w) : ∃ f : k[X], f ∈ degreeLT k w.natDegree ∧ AdjoinRoot.mk w f = x := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨p % w, ?_, ?_⟩
  · rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hw]
    exact degree_mod_lt p hw
  · rw [AdjoinRoot.mk_eq_mk, EuclideanDomain.mod_eq_sub_mul_div]
    exact ⟨-(p / w), by ring⟩

theorem exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree_aux_deg {k : Type*} [Field k] (w z : k[X]) (hw : w ≠ 0) (N : ℕ)
    (h : w * z ∈ degreeLT k N) : z ∈ degreeLT k (N - w.natDegree) := by
  rw [Polynomial.mem_degreeLT] at h ⊢
  by_cases hz : z = 0
  · simp [hz]
  · have hwz : w * z ≠ 0 := mul_ne_zero hw hz
    rw [← Polynomial.natDegree_lt_iff_degree_lt hwz, Polynomial.natDegree_mul hw hz] at h
    rw [← Polynomial.natDegree_lt_iff_degree_lt hz]
    omega

theorem exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree_aux_mul_mem {k : Type*} [Field k] (a b : ℕ) (f g : k[X])
    (hf : f ∈ degreeLT k (a + 1)) (hg : g ∈ degreeLT k (b + 1)) :
    f * g ∈ degreeLT k (a + b + 1) := by
  rw [Polynomial.mem_degreeLT] at hf hg ⊢
  calc (f * g).degree ≤ f.degree + g.degree := Polynomial.degree_mul_le f g
    _ < _ := by
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      rcases eq_or_ne g 0 with rfl | hg0
      · simp
      rw [Polynomial.degree_eq_natDegree hf0, Polynomial.degree_eq_natDegree hg0] at *
      norm_cast at *
      omega

/-- Step 3, third bullet: a `ψ ∈ (F²)^⊥` of rank `ρ = deg w` induces `ψ₀ ∈ A^*` killing `S²`
with `(u, v) ↦ ψ₀(uv)` nondegenerate. -/
theorem exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hρm : ρ ≤ m) (hf₀ : IsCoprime f₀ w)
    (hwF : ∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F)
    (ψ : k[X] →ₗ[k] k) (hψ : ∀ f ∈ F * F, ψ f = 0)
    (hk : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀) :
    ∃ ψ₀ : AdjoinRoot w →ₗ[k] k, (∀ s ∈ S * S, ψ₀ s = 0) ∧
      ∀ x : AdjoinRoot w, (∀ y : AdjoinRoot w, ψ₀ (x * y) = 0) → x = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := hf₀
  set v : AdjoinRoot w := AdjoinRoot.mk w a with hv
  set u : AdjoinRoot w := AdjoinRoot.mk w f₀ with hu
  have hvu : v * u = 1 := by
    have h := congrArg (AdjoinRoot.mk w) hab
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at h
    exact h
  -- `ψ` restricted to `P_{2m}` descends to `A`
  set P := degreeLT k (2 * m + 1) with hP
  let mkP : P →ₗ[k] AdjoinRoot w := (AdjoinRoot.mkₐ w).toLinearMap.comp P.subtype
  have hmkP : ∀ p : P, mkP p = AdjoinRoot.mk w p.1 := fun p => rfl
  have hsurj : Function.Surjective mkP := by
    intro x
    obtain ⟨f, hf, rfl⟩ := exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree_aux_lift w hw x
    refine ⟨⟨f, degreeLT_mono (by omega) hf⟩, rfl⟩
  let ψP : P →ₗ[k] k := ψ.comp P.subtype
  have hle : LinearMap.ker mkP ≤ LinearMap.ker ψP := by
    intro p hp
    rw [LinearMap.mem_ker, hmkP] at hp
    obtain ⟨z, hz⟩ := (AdjoinRoot.mk_eq_zero).1 hp
    rw [LinearMap.mem_ker]
    show ψ p.1 = 0
    have hpP := p.2
    rw [hz] at hpP ⊢
    apply hψ
    apply hwF
    have := exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree_aux_deg w z hw _ hpP
    rwa [hρ] at this
  let ψ₁ : AdjoinRoot w →ₗ[k] k :=
    ((LinearMap.ker mkP).liftQ ψP hle).comp (mkP.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hψ₁ : ∀ p : P, ψ₁ (AdjoinRoot.mk w p.1) = ψ p.1 := by
    intro p
    have h1 : (mkP.quotKerEquivOfSurjective hsurj).symm (mkP p) =
        Submodule.Quotient.mk p := by
      rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    show ((LinearMap.ker mkP).liftQ ψP hle) ((mkP.quotKerEquivOfSurjective hsurj).symm (mkP p)) = _
    rw [h1, Submodule.liftQ_apply]
    rfl
  let ψ₀ : AdjoinRoot w →ₗ[k] k := ψ₁.comp (LinearMap.mulLeft k (u * u))
  have hψ₀ : ∀ x, ψ₀ x = ψ₁ (u * u * x) := fun x => rfl
  refine ⟨ψ₀, ?_, ?_⟩
  · -- `ψ₀` kills `S²`
    have hle2 : S * S ≤ LinearMap.ker ψ₀ := by
      apply Submodule.mul_le.2
      intro s hs t ht
      obtain ⟨f₁, hf₁, h₁⟩ := (hS s).1 hs
      obtain ⟨f₂, hf₂, h₂⟩ := (hS t).1 ht
      rw [LinearMap.mem_ker, hψ₀]
      have hmem : f₁ * f₂ ∈ P := by
        have := exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree_aux_mul_mem m m f₁ f₂ (hF hf₁) (hF hf₂)
        rw [hP]; convert this using 2; ring
      have : u * u * (s * t) = AdjoinRoot.mk w (f₁ * f₂) := by
        rw [map_mul, h₁, h₂]; ring
      rw [this, hψ₁ ⟨f₁ * f₂, hmem⟩]
      exact hψ _ (Submodule.mul_mem_mul hf₁ hf₂)
    intro s hs
    exact hle2 hs
  · -- nondegeneracy
    intro x hx
    obtain ⟨f, hf, hfx⟩ := exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree_aux_lift w hw (u * u * x)
    rw [hρ] at hf
    have hfm : f ∈ degreeLT k (m + 1) := degreeLT_mono (by omega) hf
    have hker : f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0 := by
      refine ⟨hfm, fun g hg => ?_⟩
      have hmem : f * g ∈ P := by
        rcases Nat.eq_zero_or_pos ρ with h0 | hpos
        · rw [h0] at hf
          rw [Polynomial.mem_degreeLT] at hf
          have : f = 0 := by simpa using hf
          simp [this, hP]
        · have hf' : f ∈ degreeLT k (ρ - 1 + 1) := by rwa [Nat.sub_add_cancel hpos]
          have := exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree_aux_mul_mem (ρ - 1) m f g hf' hg
          exact degreeLT_mono (by omega) this
      rw [← hψ₁ ⟨f * g, hmem⟩]
      show ψ₁ (AdjoinRoot.mk w (f * g)) = 0
      have := hx (AdjoinRoot.mk w g)
      rw [hψ₀] at this
      rw [map_mul, hfx, ← this]
      congr 1
      ring
    obtain ⟨z, -, rfl⟩ := (hk f).1 hker
    have h0 : u * u * x = 0 := by
      rw [← hfx, map_mul, AdjoinRoot.mk_self, zero_mul]
    calc x = (v * u) * (v * u) * x := by rw [hvu]; ring
      _ = v * v * (u * u * x) := by ring
      _ = 0 := by rw [h0, mul_zero]

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hρm : ρ ≤ m) (hf₀ : IsCoprime f₀ w)
    (hwF : ∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F)
    (ψ : k[X] →ₗ[k] k) (hψ : ∀ f ∈ F * F, ψ f = 0)
    (hk : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀) :
    ∃ ψ₀ : AdjoinRoot w →ₗ[k] k, (∀ s ∈ S * S, ψ₀ s = 0) ∧
      ∀ x : AdjoinRoot w, (∀ y : AdjoinRoot w, ψ₀ (x * y) = 0) → x = 0 :=
  DiazModulus.exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree m ρ F hF w f₀ hw hρ hρm hf₀ hwF ψ hψ hk S hS
