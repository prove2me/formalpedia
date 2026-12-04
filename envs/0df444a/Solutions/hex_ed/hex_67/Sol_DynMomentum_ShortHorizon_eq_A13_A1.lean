-- Prove2me | solution 1 for DynMomentum.ShortHorizon.eq_A13_A1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:15:00.122737+00:00
-- url     : https://prove2.me/submissions/fc938527-aeb7-4bd1-897f-b77c85a64e0b

import Mathlib
import Definitions.hex_de.hex_03.Def_DynMomentum_ShortHorizon_Model

open DynMomentum.ShortHorizon

lemma dm_key (P : Params) (q E : ℝ) (hγ : P.γ = q ^ 2) (hq : 0 < q) (hσ : 0 < P.σ)
    (hτ : 0 < P.τ) (hD : (q - 1) * E + (q + 1) ≠ 0) :
    (P.α * (P.γ - 1) * (-(-(2 * P.α / (q * P.τ)) * E)) * (P.γ * P.σ ^ 2 * P.τ * ((q - 1) * E + (q + 1)))
        - P.α * (P.γ - 1) * (1 - E) * (P.γ * P.σ ^ 2 * P.τ * ((q - 1) * (-(2 * P.α / (q * P.τ)) * E)))) /
        (P.γ * P.σ ^ 2 * P.τ * ((q - 1) * E + (q + 1))) ^ 2 =
      rhs1 P (P.α * (P.γ - 1) * (1 - E) / (P.γ * P.σ ^ 2 * P.τ * ((q - 1) * E + (q + 1)))) := by
  simp only [rhs1]
  rw [hγ]
  obtain ⟨D, hDdef⟩ : ∃ D, D = (q - 1) * E + (q + 1) := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  field_simp
  rw [hDdef]
  ring

theorem solution (P : Params) (hP : P.Standing) (T : ℝ) (hT0 : 0 ≤ T) (hTτ : T ≤ P.τ)
    (hD : 0 < P.D T 0) :
    (∀ u ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt
        (fun t => P.α * (P.γ - 1) * (1 - P.expo T t) / (P.γ * P.σ ^ 2 * P.τ * P.D T t))
        (rhs1 P (P.α * (P.γ - 1) * (1 - P.expo T u) / (P.γ * P.σ ^ 2 * P.τ * P.D T u)))
        (Set.Icc 0 T) u) ∧
    P.α * (P.γ - 1) * (1 - P.expo T T) / (P.γ * P.σ ^ 2 * P.τ * P.D T T) = 0 := by
  obtain ⟨hα, -, hσ, hτ, hγ⟩ := hP
  have hq : 0 < Real.sqrt P.γ := Real.sqrt_pos.mpr hγ
  have hγq : P.γ = Real.sqrt P.γ ^ 2 := (Real.sq_sqrt hγ.le).symm
  set k := 2 * P.α / (Real.sqrt P.γ * P.τ) with hk
  have hkpos : 0 < k := by positivity
  have he : ∀ u, HasDerivAt (fun t => P.expo T t) (-k * P.expo T u) u := by
    intro u
    have h1 : HasDerivAt (fun t => 2 * P.α * (T - t) / (Real.sqrt P.γ * P.τ)) (-k) u := by
      have := ((hasDerivAt_id u).const_sub T).const_mul (2 * P.α) |>.div_const
        (Real.sqrt P.γ * P.τ)
      exact this.congr_deriv (by rw [hk]; ring)
    have := h1.exp
    simp only [Params.expo]
    convert this using 1
    ring
  have hDpos : ∀ u ∈ Set.Icc (0 : ℝ) T, 0 < P.D T u := by
    intro u hu
    by_cases h1 : 1 ≤ Real.sqrt P.γ
    · unfold Params.D
      have : 0 ≤ P.expo T u := (Real.exp_pos _).le
      nlinarith
    · have hle : P.expo T u ≤ P.expo T 0 := by
        unfold Params.expo
        apply Real.exp_le_exp.mpr
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [hu.1]
      unfold Params.D at hD ⊢
      nlinarith
  refine ⟨fun u hu => ?_, ?_⟩
  · apply HasDerivAt.hasDerivWithinAt
    have hDu := hDpos u hu
    have hden : HasDerivAt (fun t => P.γ * P.σ ^ 2 * P.τ * P.D T t)
        (P.γ * P.σ ^ 2 * P.τ * ((Real.sqrt P.γ - 1) * (-k * P.expo T u))) u := by
      have := (((he u).const_mul (Real.sqrt P.γ - 1)).add_const (Real.sqrt P.γ + 1)).const_mul
        (P.γ * P.σ ^ 2 * P.τ)
      simpa [Params.D] using this
    have hnum : HasDerivAt (fun t => P.α * (P.γ - 1) * (1 - P.expo T t))
        (P.α * (P.γ - 1) * (-(-k * P.expo T u))) u :=
      ((he u).const_sub 1).const_mul _
    refine (hnum.div hden (by positivity)).congr_deriv ?_
    have key := dm_key P (Real.sqrt P.γ) (P.expo T u) hγq hq hσ hτ
      (by simpa [Params.D] using hDu.ne')
    simp only [Params.D, hk]
    exact key
  · have : P.expo T T = 1 := by simp [Params.expo]
    rw [this]; ring
