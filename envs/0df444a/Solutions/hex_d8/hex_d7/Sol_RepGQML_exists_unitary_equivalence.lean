-- Prove2me | solution 1 for RepGQML.exists_unitary_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:39:55.721048+00:00
-- url     : https://prove2.me/submissions/bc2f3d4f-f0af-4a79-9a3d-c0d802ace5c1

import Mathlib
import Definitions.hex_3d.hex_3f.Def_RepGQML_IsUnitaryRep
import Definitions.hex_2b.hex_6a.Def_RepGQML_AreEquivalent

open RepGQML

theorem solution {G V W : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) (hρu : IsUnitaryRep ρ) (hσu : IsUnitaryRep σ)
    (h : AreEquivalent ρ σ) :
    ∃ e : V ≃ₗᵢ[ℂ] W, ∀ (g : G) (v : V), e (ρ g v) = σ g (e v) := by
  obtain ⟨φ, hφeq, hφbij⟩ := h
  have hφ : ∀ g v, φ (ρ g v) = σ g (φ v) := fun g v => LinearMap.congr_fun (hφeq g) v
  by_cases hV : ∃ v₀ : V, v₀ ≠ 0
  swap
  · push_neg at hV
    have hnorm : ∀ v, ‖φ v‖ = ‖v‖ := by
      intro v
      rw [hV v, map_zero, norm_zero, norm_zero]
    let e : V ≃ₗᵢ[ℂ] W := LinearIsometryEquiv.ofSurjective ⟨φ, hnorm⟩ hφbij.2
    refine ⟨e, fun g v => ?_⟩
    show φ (ρ g v) = σ g (φ v)
    exact hφ g v
  obtain ⟨v₀, hv₀⟩ := hV
  -- unitarity: the adjoint of `ρ g` is `ρ g⁻¹`
  have invρ : ∀ (g : G) (v : V), ρ g (ρ g⁻¹ v) = v := by
    intro g v
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have invσ : ∀ (g : G) (w : W), σ g (σ g⁻¹ w) = w := by
    intro g w
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have keyρ : ∀ (g : G) (x y : V), inner ℂ (ρ g x) y = inner ℂ x (ρ g⁻¹ y) := by
    intro g x y
    have := hρu g x (ρ g⁻¹ y)
    rw [invρ] at this
    exact this
  have keyσ : ∀ (g : G) (x y : W), inner ℂ (σ g x) y = inner ℂ x (σ g⁻¹ y) := by
    intro g x y
    have := hσu g x (σ g⁻¹ y)
    rw [invσ] at this
    exact this
  -- the positive operator `A = φ† φ` commutes with `ρ`
  let A : V →ₗ[ℂ] V := LinearMap.adjoint φ ∘ₗ φ
  have hAinner : ∀ v w, inner ℂ (A v) w = inner ℂ (φ v) (φ w) := by
    intro v w
    show inner ℂ (LinearMap.adjoint φ (φ v)) w = inner ℂ (φ v) (φ w)
    rw [LinearMap.adjoint_inner_left]
  have hAint : ∀ g v, A (ρ g v) = ρ g (A v) := by
    intro g v
    apply ext_inner_right ℂ
    intro w
    rw [hAinner, hφ, keyσ, ← hφ, ← hAinner, keyρ]
  have := hρ
  let Aint : Representation.IntertwiningMap ρ ρ :=
    A.intertwiningMap_of_isIntertwiningMap ρ ρ hAint
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 Aint
  have hAc : ∀ v, A v = c • v := by
    intro v
    have : Aint v = c • v := by
      rw [← hc]
      simp [Representation.IntertwiningMap.smul_apply]
    exact this
  -- the norm relation `‖φ v‖² = (re c) ‖v‖²`
  have hnormsq : ∀ v, ‖φ v‖ ^ 2 = RCLike.re c * ‖v‖ ^ 2 := by
    intro v
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (φ v), ← hAinner v v, hAc, inner_smul_left,
      RCLike.mul_re, RCLike.conj_re, RCLike.conj_im, inner_self_im, mul_zero, sub_zero,
      inner_self_eq_norm_sq (𝕜 := ℂ) v]
  have hφv₀ : φ v₀ ≠ 0 := fun h0 => hv₀ (hφbij.1 (by rw [h0, map_zero]))
  have hr : 0 < RCLike.re c := by
    have h1 := hnormsq v₀
    have h2 : 0 < ‖φ v₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hφv₀) 2
    have h3 : 0 < ‖v₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv₀) 2
    by_contra hneg
    push_neg at hneg
    nlinarith
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt (RCLike.re c) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hr
  have hs2 : s ^ 2 = RCLike.re c := by rw [hsdef]; exact Real.sq_sqrt hr.le
  have hnorm' : ∀ v, ‖φ v‖ = s * ‖v‖ := by
    intro v
    have h := hnormsq v
    have h' : (s * ‖v‖) ^ 2 = RCLike.re c * ‖v‖ ^ 2 := by
      rw [mul_pow, hs2]
    exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _)) two_ne_zero).mp
      (h.trans h'.symm)
  let ψ : V →ₗ[ℂ] W := ((s : ℂ)⁻¹) • φ
  have hψ : ∀ v, ψ v = ((s : ℂ)⁻¹) • φ v := fun v => rfl
  have hnorm : ∀ v, ‖ψ v‖ = ‖v‖ := by
    intro v
    rw [hψ, norm_smul, hnorm', norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      inv_mul_cancel_left₀ hs.ne']
  have hsurj : Function.Surjective ψ := by
    intro w
    obtain ⟨v, hv⟩ := hφbij.2 w
    refine ⟨(s : ℂ) • v, ?_⟩
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [hψ, map_smul, hv, smul_smul, inv_mul_cancel₀ hs', one_smul]
  let e : V ≃ₗᵢ[ℂ] W := LinearIsometryEquiv.ofSurjective ⟨ψ, hnorm⟩ hsurj
  refine ⟨e, fun g v => ?_⟩
  show ψ (ρ g v) = σ g (ψ v)
  rw [hψ, hψ, hφ, map_smul]
