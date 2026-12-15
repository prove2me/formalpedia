-- Prove2me | solution 1 for BrownOzawa.stinespring_unique
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:57:33.132824+00:00
-- url     : https://prove2.me/submissions/f03ad86d-4ec0-4d1f-bd84-1f1500efd973

import Definitions.hex_40.hex_f7.Def_BrownOzawa_StinespringUnique
import Mathlib

/-!
# Uniqueness of minimal Stinespring dilations (Brown–Ozawa, after Theorem 1.5.3)

Let `φ : A → 𝔹(H)` be completely positive, and let `(π₁, K₁, V₁)` and `(π₂, K₂, V₂)` be two
Stinespring dilations of `φ`, i.e. `φ(a) = V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂`, which are *minimal*:
`π_i(A) V_i H` spans a dense subspace of `K_i`. Then there is a unitary `U : K₁ → K₂` with
`U V₁ = V₂` and `U π₁(a) = π₂(a) U`.

Only the equality `V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂` is used, so `φ` does not appear in the statement.

The proof is the usual one. Both families `π_i(a) V_i ξ` have the same Gram matrix
`⟪π_i(a) V_i ξ, π_i(b) V_i η⟫ = ⟪ξ, V_i⋆ π_i(a⋆b) V_i η⟫`, so `π₁(a) V₁ ξ ↦ π₂(a) V₂ ξ` extends
to a linear isometry from the span, which is dense, and hence to all of `K₁`. Its range is closed
and contains a dense set, so it is onto.
-/

open scoped InnerProductSpace
open ContinuousLinearMap

noncomputable section

namespace BrownOzawa

namespace StinespringUnique

universe u v w₁ w₂

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w₁} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]



variable (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)











omit [CompleteSpace H] in
lemma T_lmul (a : A) (x : (A × H) →₀ ℂ) : T π V (lmul a x) = π a (T π V x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p c =>
    simp [lmul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, T_single, map_smul,
      map_mul]

omit [CompleteSpace H] in
lemma T_single_one (ξ : H) : T π V (Finsupp.single (1, ξ) 1) = V ξ := by
  simp [T_single]

variable {K₂ : Type w₂} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
variable {π V} {π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)} {V₂ : H →L[ℂ] K₂}











variable {h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂}
  {h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K)}
  {h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)}

lemma unitary_T (x : (A × H) →₀ ℂ) : unitary π V π₂ V₂ h h₁ h₂ (T π V x) = T π₂ V₂ x :=
  isoExt_T h h₁ x

lemma unitary_V (ξ : H) : unitary π V π₂ V₂ h h₁ h₂ (V ξ) = V₂ ξ := by
  rw [← T_single_one π V, unitary_T, T_single_one]

lemma unitary_rep (a : A) (w : K) :
    unitary π V π₂ V₂ h h₁ h₂ (π a w) = π₂ a (unitary π V π₂ V₂ h h₁ h₂ w) := by
  refine (denseRange_T π V h₁).induction_on (p := fun w =>
    unitary π V π₂ V₂ h h₁ h₂ (π a w) = π₂ a (unitary π V π₂ V₂ h h₁ h₂ w)) w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  rw [← T_lmul, unitary_T, unitary_T, T_lmul]

end StinespringUnique

end BrownOzawa
end

/-!
# Uniqueness of minimal Stinespring dilations (Brown–Ozawa, after Theorem 1.5.3)

Let `φ : A → 𝔹(H)` be completely positive, and let `(π₁, K₁, V₁)` and `(π₂, K₂, V₂)` be two
Stinespring dilations of `φ`, i.e. `φ(a) = V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂`, which are *minimal*:
`π_i(A) V_i H` spans a dense subspace of `K_i`. Then there is a unitary `U : K₁ → K₂` with
`U V₁ = V₂` and `U π₁(a) = π₂(a) U`.

Only the equality `V₁⋆ π₁(a) V₁ = V₂⋆ π₂(a) V₂` is used, so `φ` does not appear in the statement.

The proof is the usual one. Both families `π_i(a) V_i ξ` have the same Gram matrix
`⟪π_i(a) V_i ξ, π_i(b) V_i η⟫ = ⟪ξ, V_i⋆ π_i(a⋆b) V_i η⟫`, so `π₁(a) V₁ ξ ↦ π₂(a) V₂ ξ` extends
to a linear isometry from the span, which is dense, and hence to all of `K₁`. Its range is closed
and contains a dense set, so it is onto.
-/

open scoped InnerProductSpace
open ContinuousLinearMap

noncomputable section

section
open BrownOzawa

section
open BrownOzawa.StinespringUnique

universe u v w₁ w₂

variable {A : Type u} [CStarAlgebra A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type w₁} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

variable (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)

variable {K₂ : Type w₂} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
variable {π V} {π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)} {V₂ : H →L[ℂ] K₂}

variable {h : ∀ a, adjoint V ∘L π a ∘L V = adjoint V₂ ∘L π₂ a ∘L V₂}
  {h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K)}
  {h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)}

end
open BrownOzawa.StinespringUnique
theorem solution
    {A : Type*} [CStarAlgebra A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K₁ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    {K₂ : Type*} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (π₁ : A →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (V₁ : H →L[ℂ] K₁)
    (π₂ : A →⋆ₐ[ℂ] (K₂ →L[ℂ] K₂)) (V₂ : H →L[ℂ] K₂)
    (h : ∀ a, adjoint V₁ ∘L π₁ a ∘L V₁ = adjoint V₂ ∘L π₂ a ∘L V₂)
    (h₁ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₁ p.1 (V₁ p.2)) : Set K₁))
    (h₂ : Dense (Submodule.span ℂ (Set.range fun p : A × H => π₂ p.1 (V₂ p.2)) : Set K₂)) :
    ∃ U : K₁ ≃ₗᵢ[ℂ] K₂, (∀ ξ, U (V₁ ξ) = V₂ ξ) ∧ ∀ a w, U (π₁ a w) = π₂ a (U w) :=
  ⟨unitary π₁ V₁ π₂ V₂ h h₁ h₂, unitary_V, unitary_rep⟩
