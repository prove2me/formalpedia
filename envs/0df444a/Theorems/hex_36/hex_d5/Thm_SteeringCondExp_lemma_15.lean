-- Prove2me | Theorems.hex_36.hex_d5.Thm_SteeringCondExp_lemma_15
-- name    : SteeringCondExp.lemma_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:57.094473+00:00
-- url     : https://prove2.me/theorems/36d55d47-dea0-5eb1-b052-4ee2061ec4bb
-- title:
--   Lemma 15 — conditional expectations $M\bar\otimes B(K)\to N\otimes1$ are product maps $E\otimes\sigma$
-- statement:
--   Let $N\subset M\subset B(H)$ be an irreducible subfactor and $F:M\bar\otimes B(K)\to N\otimes 1$ a normal conditional expectation (on $H\otimes K$). Then there are a normal conditional expectation $E:M\to N$ and a normal state $\sigma$ on $B(K)$ with $F=E\otimes\sigma$ (38), i.e. $F(x\otimes y)=\sigma(y)\,E(x)\otimes1$ for $x\in M$, $y\in B(K)$.
--
--   Differences from the source:
--   - encoding: normal (ultraweakly continuous) positive functional on a von Neumann algebra → a ↦ Σ_n ⟨ξ_n, a ξ_n⟩ on the algebra, Σ_n ‖ξ_n‖² < ∞ (IsNormalPosOn); reason: standard characterization of normal positive functionals; Mathlib has no σ-weak topology; same functionals
--   - encoding: normal (ultraweakly continuous) positive map / conditional expectation → positive linear map E on the domain set with φ ∘ E normal for every normal positive φ on the range (IsNormalCondExp); reason: for positive maps this is equivalent to ultraweak continuity; unitality follows from E|_N = id
--   - encoding: functionals and maps defined on a von Neumann algebra → functions on B(H) whose values are constrained only on the algebra; reason: only the values on the algebra enter every clause; no instance changes
--   - encoding: tensor product decomposition H = H₀ ⊗ H₁ (suppressing the unitary V) → a bounded bilinear τ : H₀ × H₁ → H with ⟨τ(a,b), τ(c,d)⟩ = ⟨a,c⟩⟨b,d⟩ and dense span (IsHilbertTensor); x ⊗ y is any operator T with T(τ(a,b)) = τ(xa, yb); reason: universal property of the Hilbert tensor product: τ is the unitary V; H₀, H₁ range over Hilbert spaces in Type
--   - encoding: M ⊗̄ B(K) → (M′ ⊗ 1)′ on H ⊗ K (vnTensorFull); reason: commutation theorem (M ⊗̄ B(K))′ = M′ ⊗ 1
--   - encoding: F = E ⊗ σ → F(x ⊗ y) = σ(y) E(x) ⊗ 1 for x ∈ M, y ∈ B(K); reason: a normal map on M ⊗̄ B(K) is determined by its values on elementary tensors
--   - encoding: Hilbert space K carrying a normal state σ on B(K) → [Nontrivial K]; reason: for K = 0 every space is 0, F exists, but B(0) has no state, so the statement is false; Nontrivial K excludes only that degenerate case, where the source's σ cannot exist
-- source:
--   arXiv:2608.10783v1, Lemma 15, p. 16 (PDF page 16)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators
import Definitions.hex_da.hex_ae.Def_SteeringCondExp_Tensor

open scoped InnerProductSpace ComplexOrder

namespace SteeringCondExp

/-- Lemma 15 (arXiv:2608.10783v1, p. 16): let `N ⊂ M` be an irreducible subfactor on `H` and
`F : M ⊗̄ B(K) → N ⊗ 1` a normal conditional expectation (on `H ⊗ K`, given by `τ(a, b) = a ⊗ b`).
Then `F = E ⊗ σ` (38) for a normal conditional expectation `E : M → N` and a normal state `σ` on
`B(K)`: `F(x ⊗ y) = σ(y) E(x) ⊗ 1` for `x ∈ M`, `y ∈ B(K)` (which determines the normal map `F`). -/
theorem lemma_15 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K]
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (τ : H →L[ℂ] K →L[ℂ] L) (hτ : IsHilbertTensor τ)
    (N M : VonNeumannAlgebra H) (hNM : IsIrreducibleSubfactor N M)
    (F : (L →L[ℂ] L) → (L →L[ℂ] L))
    (hF : IsNormalCondExp (vnTensorFull τ (M : Set (H →L[ℂ] H))) (ampSet τ (N : Set (H →L[ℂ] H))) F) :
    ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalCondExp M N E ∧
      ∃ σ : (K →L[ℂ] K) → ℂ, IsNormalStateOn Set.univ 1 σ ∧
        ∀ x ∈ M, ∀ (y : K →L[ℂ] K) (T S : L →L[ℂ] L),
          IsTensorOp τ x y T → IsTensorOp τ (E x) 1 S → F T = σ y • S := by sorry

end SteeringCondExp
