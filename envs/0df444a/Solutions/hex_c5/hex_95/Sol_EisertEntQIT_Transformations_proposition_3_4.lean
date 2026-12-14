-- Prove2me | solution 1 for EisertEntQIT.Transformations.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:08:13.712038+00:00
-- url     : https://prove2.me/submissions/95c1fca7-eafe-4270-b584-2abe3be8ff40

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

open EisertEntQIT.Transformations
open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

namespace P2M_c59511e3

open Matrix

def Good {a b a' b' : Type} (Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ) :
    Prop :=
  (∀ X Y, Λ (X + Y) = Λ X + Λ Y) ∧ (∀ (c : ℂ) X, Λ (c • X) = c • Λ X) ∧
    (∀ X, X.PosSemidef → (Λ X).PosSemidef)

lemma good_of_isLOCC {a b a' b' : Type}
    {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : WildeQIT.EntManip.IsLOCC Λ) : Good Λ := by
  induction h with
  | oneWayAB h =>
    obtain ⟨X, _, κ, _, F, G, _, hΛ⟩ := h
    refine ⟨fun X Y => ?_, fun c X => ?_, fun X hX => ?_⟩
    · simp only [hΛ, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    · simp only [hΛ, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    · rw [hΛ]
      exact posSemidef_sum _ fun x _ => posSemidef_sum _ fun k _ =>
        posSemidef_sum _ fun l _ => hX.mul_mul_conjTranspose_same _
  | oneWayBA h =>
    obtain ⟨X, _, κ, _, F, G, _, hΛ⟩ := h
    refine ⟨fun X Y => ?_, fun c X => ?_, fun X hX => ?_⟩
    · simp only [hΛ, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    · simp only [hΛ, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    · rw [hΛ]
      exact posSemidef_sum _ fun x _ => posSemidef_sum _ fun k _ =>
        posSemidef_sum _ fun l _ => hX.mul_mul_conjTranspose_same _
  | comp h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun X Y => ?_, fun c X => ?_, fun X hX => ?_⟩
    · simp [Function.comp, ih₁.1, ih₂.1]
    · simp [Function.comp, ih₁.2.1, ih₂.2.1]
    · exact ih₂.2.2 _ (ih₁.2.2 _ hX)

lemma range_le_of_ker {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hker : ∀ x, B *ᵥ x = 0 → A *ᵥ x = 0) :
    LinearMap.range (Matrix.toLin' A) ≤ LinearMap.range (Matrix.toLin' B) := by
  rintro y ⟨x, rfl⟩
  have hT : (Matrix.toEuclideanLin B).adjoint = Matrix.toEuclideanLin B := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB.eq]
  have hmem : WithLp.toLp 2 (Matrix.toLin' A x) ∈
      (LinearMap.ker (Matrix.toEuclideanLin B))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hw' : B *ᵥ WithLp.ofLp w = 0 := by
      have := congrArg WithLp.ofLp hw
      simpa using this
    have hAw := hker _ hw'
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toLin'_apply]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec]
    have : star (WithLp.ofLp w) ᵥ* A = 0 := by
      rw [← hA.eq, ← Matrix.star_mulVec, hAw, star_zero]
    rw [this, zero_dotProduct]
  rw [LinearMap.orthogonal_ker, hT] at hmem
  obtain ⟨z, hz⟩ := hmem
  refine ⟨WithLp.ofLp z, ?_⟩
  have := congrArg WithLp.ofLp hz
  simpa using this

end P2M_c59511e3

theorem solution {N : ℕ} (σ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hσ : IsDensityMatrix σ) (hρ : IsDensityMatrix ρ) (hσρ : LOCCReach σ ρ)
    (E : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hE : WildeQIT.EntManip.IsLOCC E) (hEσ : E σ = ρ)
    (n : ℕ) (μ : Fin n → ℝ) (ψ : Fin n → EuclideanSpace ℂ (Fin N × Fin N))
    (hdec : IsPureDecomp σ μ ψ) :
    ∀ i, LinearMap.range (Matrix.toLin' (E (pureDensity (ψ i)))) ≤
      LinearMap.range (Matrix.toLin' ρ) := by
  intro i
  obtain ⟨hadd, hsmul, hpos⟩ := P2M_c59511e3.good_of_isLOCC hE
  obtain ⟨hμpos, hμsum, hψnorm, hσ_eq⟩ := hdec
  have hPD : ∀ j, (pureDensity (ψ j)).PosSemidef := by
    intro j
    have : pureDensity (ψ j) = Matrix.vecMulVec (⇑(ψ j)) (star ⇑(ψ j)) := by
      ext a b
      simp [pureDensity, Matrix.vecMulVec]
    rw [this]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hApsd : ∀ j, (E (pureDensity (ψ j))).PosSemidef := fun j => hpos _ (hPD j)
  have hE0 : E 0 = 0 := by
    have := hsmul 0 0
    simpa using this
  have hEsum : ∀ (s : Finset (Fin n)) (f : Fin n → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ),
      E (∑ j ∈ s, f j) = ∑ j ∈ s, E (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hE0
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have hρ_eq : ρ = ∑ j, (μ j : ℂ) • E (pureDensity (ψ j)) := by
    rw [← hEσ, hσ_eq, hEsum]
    exact Finset.sum_congr rfl (fun j _ => hsmul _ _)
  have hker : ∀ x, ρ *ᵥ x = 0 → E (pureDensity (ψ i)) *ᵥ x = 0 := by
    intro x hx
    have h0 : star x ⬝ᵥ (ρ *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [hρ_eq, Matrix.sum_mulVec, dotProduct_sum] at h0
    simp only [Matrix.smul_mulVec, dotProduct_smul] at h0
    have hnn : ∀ j ∈ Finset.univ,
        0 ≤ (μ j : ℂ) • (star x ⬝ᵥ (E (pureDensity (ψ j)) *ᵥ x)) := by
      intro j _
      rw [smul_eq_mul]
      exact mul_nonneg (Complex.zero_le_real.mpr (hμpos j).le)
        ((hApsd j).dotProduct_mulVec_nonneg x)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ _)
    rw [smul_eq_mul, mul_eq_zero] at this
    rcases this with h | h
    · exact absurd h (Complex.ofReal_ne_zero.mpr (hμpos i).ne')
    · exact ((hApsd i).dotProduct_mulVec_zero_iff x).mp h
  exact P2M_c59511e3.range_le_of_ker _ _ (hApsd i).1 hρ.1.1 hker
