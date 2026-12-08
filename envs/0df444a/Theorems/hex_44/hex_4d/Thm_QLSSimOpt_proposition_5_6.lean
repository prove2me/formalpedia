-- Prove2me | Theorems.hex_44.hex_4d.Thm_QLSSimOpt_proposition_5_6
-- name    : QLSSimOpt.proposition_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:21.918864+00:00
-- url     : https://prove2.me/theorems/444d4990-829e-5395-9c37-a888f31b588e
-- title:
--   Proposition 5.6 — matrix-only refinement with η = ε/1024: acceptance > 1/65536, accepted state within ε/2 of x, O(κ log(1/ε)) queries
-- statement:
--   Let $\eta=\varepsilon/1024$.
--   (1) Under the upper-bound normalization ($\kappa\ge2$, $A$ Hermitian invertible, $\|A\|\le1$, $\|A^{-1}\|\le\kappa$, $\|b\|=1$) and $0<\varepsilon<1/2$: for every unit $|\Psi\rangle_{AGD}$ satisfying (10) ($(\langle0|_A\otimes I)|\Psi\rangle=\beta|u\rangle+|h\rangle$, $Ph=0$, $\beta\in[1/32,1]$), every unitary $F$ on $F\otimes GD$ whose $F=0$ block is $R_{\delta,\eta}(H/\alpha_H)$ (34) and every unitary $C$ on $C\otimes D$ whose $C=0$ block is $c(A)$ for a real polynomial $c$ with Lemma 5.4's two bounds at $\eta$: the vector selected by $\Pi_{\rm succ}$ (9), $|z\rangle=(\langle0|_A\langle0|_F\langle0|_C\langle2|_G\otimes I_D)\,C\,F\,|\Psi\rangle|0\rangle_F|0\rangle_C$, has acceptance probability $\|z\|^2>1/65536$, and $\|z/\|z\|-A^{-1}b/\|A^{-1}b\|\|\le\varepsilon/2$.
--   (2) There is an absolute $C>0$ such that for every $d\ge1$, $a$, $\kappa\ge2$ and $0<\varepsilon<1/2$ there are a real polynomial $c$ with Lemma 5.4's two bounds at $\eta$ and qubit-level FilterKernel and CorrectSolution circuits at $\eta$ (blocks (34) and $c(A)$ on the embedded spaces for every admissible $A$, $U_A$) using together at most $C\kappa\log(1/\varepsilon)$ matrix queries, at most $C\kappa(a+1)\log(1/\varepsilon)$ extra gates and no vector query.
--
--   Differences from the source:
--   - generalization: "apply FilterKernel and CorrectSolution" (the circuits of Lemmas 5.2 and 5.5) → every unitary with the block R_{δ,η}(H/α_H) and every unitary with the block c(A) for a polynomial c with Lemma 5.4's two bounds, on any registers A, F, C; reason: the proof (pp. 23-24) uses only (34), (35), (38), (39) and |c| ≤ 3/4; the paper's circuits are instances
--   - reading: O(·) / Ω(·) bounds and "absolute constant" → one absolute constant (C > 0, or c > 0 for Ω) chosen before every parameter and before the instance; reason: standard absolute-constant reading of the asymptotic notation (pp. 6-33); never a per-parameter constant
--   - encoding: log (natural, §2.1) → `Real.log`; log(1/ε) > log 2 > 0 on 0 < ε < 1/2, log d = 0 at d = 1, log κ ≥ log 2; reason: same values on the stated domains
--   - encoding: C^d, H_GD, finite-dimensional Hilbert spaces → vectors and matrices indexed by an arbitrary finite type (`EuclideanSpace ℂ ι`, `Matrix ι ι ℂ`); reason: every finite-dimensional space is such a space and every such type is one; same instances
--   - reading: "the procedure uses O(κ log(1/ε)) matrix queries, O(κ(a + 1) log(1/ε)) extra gates, and no vector queries" → part (2): existence of the two circuits with these joint counts; reason: the measurement {Π_succ, I − Π_succ} itself costs no query; its O(a + log κ + 1) gates are absorbed (p. 24)
--   - reading: C^d stored on a ⌈log₂ d⌉-qubit data register with zero amplitudes on unused basis states (§2.1, p. 6); Definition 2.1 for d not a power of two left implicit → `dataEmb d` places index j at the bit string of j; `IsBlockEncOn`: U unitary, α > 0, δ ≥ 0, the signal-zero block maps the embedded C^d and the unused basis states each into itself, and ‖A − α·(block on C^d)‖ ≤ δ; `IsStatePrepOn`: U_b|0ⁿ⟩ = |b⟩ zero-padded; reason: the paper does not say what the block does on padding states; for d = 2ⁿ the invariance clause is empty and this is literally Definition 2.1 and Problem 2.2
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 5.6, p. 23

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_3d.hex_08.Def_QLSSimOpt_Refine

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

/-- Proposition 5.6 (matrix-only refinement), arXiv:2609.33686v1, p. 23, with `η = ε/1024`.
(1) Under the upper-bound normalization, for every unit `|Ψ⟩_{AGD}` satisfying (10)
(`(⟨0|_A ⊗ I)|Ψ⟩ = β|u⟩ + |h⟩`, `Ph = 0`, `β ∈ [1/32, 1]`), every unitary `F` on `F ⊗ GD` whose `F = 0`
block is `R_{δ,η}(H/α_H)` (34) and every unitary `C` on `C ⊗ D` whose `C = 0` block is `c(A)` for a
real polynomial `c` with the two bounds of Lemma 5.4 at `η`: the vector selected by `Π_succ` (9),
`|z⟩ = (⟨0|_A⟨0|_F⟨0|_C⟨2|_G ⊗ I_D) C F |Ψ⟩|0⟩_F|0⟩_C`, has acceptance probability
`‖z‖² > 1/65536`, and the accepted state is within `ε/2` of `|x⟩ = A⁻¹b/‖A⁻¹b‖`.
(2) There is an absolute `C` such that the qubit-level `FilterKernel` and `CorrectSolution` circuits
at `η = ε/1024` (blocks as in (34), (38) for a polynomial with Lemma 5.4's bounds) exist with together
at most `Cκ log(1/ε)` matrix queries, at most `Cκ(a+1) log(1/ε)` extra gates and no vector query. -/
theorem proposition_5_6 :
    (∀ {ι ιA ιF ιC : Type} [Fintype ι] [DecidableEq ι] [Fintype ιA] [DecidableEq ιA]
        [Fintype ιF] [DecidableEq ιF] [Fintype ιC] [DecidableEq ιC]
        (a0 : ιA) (f0 : ιF) (c0 : ιC) (κ ε : ℝ) (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
        (Ψ : EuclideanSpace ℂ (ιA × (Fin 4 × ι))) (β' : ℝ) (h : EuclideanSpace ℂ (Fin 4 × ι))
        (Fop : Matrix (ιF × (Fin 4 × ι)) (ιF × (Fin 4 × ι)) ℂ) (cpoly : Polynomial ℝ)
        (Cop : Matrix (ιC × ι) (ιC × ι) ℂ),
        2 ≤ κ → A.IsHermitian → IsUnit A → specNorm A ≤ 1 → specNorm A⁻¹ ≤ κ → ‖b‖ = 1 →
        0 < ε → ε < 1 / 2 → ‖Ψ‖ = 1 →
        (WithLp.toLp 2 fun x => Ψ (a0, x) : EuclideanSpace ℂ (Fin 4 × ι)) =
          (β' : ℂ) • targetU κ A b + h →
        act (kerP κ A) h = 0 → 1 / 32 ≤ β' → β' ≤ 1 →
        Fop ∈ Matrix.unitaryGroup (ιF × (Fin 4 × ι)) ℂ →
        (∀ x y, Fop (f0, x) (f0, y) = matPoly (filterPoly (filterDelta κ) (ε / 1024))
          ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A) x y) →
        Cop ∈ Matrix.unitaryGroup (ιC × ι) ℂ →
        (∀ i j, Cop (c0, i) (c0, j) = matPoly cpoly A i j) →
        (∀ x : ℝ, |x| ≤ 1 → |cpoly.eval x| ≤ 3 / 4) →
        (∀ x : ℝ, κ⁻¹ ≤ |x| → |x| ≤ 1 →
          |cpoly.eval x - (1 + (κ ^ 2)⁻¹ * (x ^ 2)⁻¹) / 4| ≤ ε / 1024 / 2) →
          let z : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i =>
            ∑ i', Cop (c0, i) (c0, i') * ∑ x, Fop (f0, (2, i')) (f0, x) * Ψ (a0, x)
          1 / 65536 < ‖z‖ ^ 2 ∧ ‖normalizedVec z - normalizedVec (act A⁻¹ b)‖ ≤ ε / 2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (d a : ℕ) (κ ε : ℝ), 1 ≤ d → 2 ≤ κ → 0 < ε → ε < 1 / 2 →
      ∃ (cpoly : Polynomial ℝ) (f cq : ℕ)
        (cF : QLSCircuit a (Nat.clog 2 d) (f + (2 + Nat.clog 2 d)))
        (cC : QLSCircuit a (Nat.clog 2 d) (cq + Nat.clog 2 d)),
        (∀ x : ℝ, |x| ≤ 1 → |cpoly.eval x| ≤ 3 / 4) ∧
        (∀ x : ℝ, κ⁻¹ ≤ |x| → |x| ≤ 1 →
          |cpoly.eval x - (1 + (κ ^ 2)⁻¹ * (x ^ 2)⁻¹) / 4| ≤ ε / 1024 / 2) ∧
        ((cF.queries .mat + cC.queries .mat : ℕ) : ℝ) ≤ C * κ * Real.log (1 / ε) ∧
        ((cF.gates + cC.gates : ℕ) : ℝ) ≤ C * κ * (a + 1) * Real.log (1 / ε) ∧
        cF.queries .vec = 0 ∧ cC.queries .vec = 0 ∧
        ∀ (A : Matrix (Fin d) (Fin d) ℂ)
          (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
          (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
          A.IsHermitian → IsUnit A → specNorm A ≤ 1 → specNorm A⁻¹ ≤ κ →
          IsBlockEncOn (dataEmb d) 1 0 UA A →
            ActsOnEmbeddedAs (gdEmb d) (zeroBlock (cF.mat (qlsOrc UA Ub)))
              (matPoly (filterPoly (filterDelta κ) (ε / 1024))
                ((((alphaH κ)⁻¹ : ℝ) : ℂ) • auxH κ A)) ∧
            ActsOnEmbeddedAs (dataEmb d) (zeroBlock (cC.mat (qlsOrc UA Ub))) (matPoly cpoly A)) := by sorry

end QLSSimOpt
