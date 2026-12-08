-- Prove2me | Theorems.hex_13.hex_27.Thm_MultiQHT_theorem_5_4
-- name    : MultiQHT.theorem_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:12.773306+00:00
-- url     : https://prove2.me/theorems/1327256d-907a-5165-8204-a00d140a32ac
-- title:
--   Theorem 5.4 — almost-exact asymptotics for $M$-ary testing, dominated by the pairs in $\mathcal I^\star$, constants $1/(2|\mathcal I^\star|)$ and $4$ (factor $8|\mathcal I^\star|$)
-- statement:
--   Let $(p_i,\rho_i)_{i=1}^M$ be an ensemble of density operators on a separable Hilbert space with priors $p_i\in(0,1)$ summing to $1$. Let $\mathcal I^\star=\{(i,j):i<j,\ C(\rho_i,\rho_j)=C(\rho_1,\dots,\rho_M)\}$ (97). Suppose the Nussbaum–Szkoła distributions of each pair in $\mathcal I^\star$ satisfy (91), and let $\alpha^\star_{ij}\in(0,1)$ satisfy (99): $C(\rho_1,\dots,\rho_M)=(1-\alpha^\star_{ij})D_{\alpha^\star_{ij}}(\rho_i\|\rho_j)$. Put
--   $$S(n)=\sum_{(i,j)\in\mathcal I^\star}\frac{p_i^{\alpha^\star_{ij}}p_j^{1-\alpha^\star_{ij}}}{\alpha^\star_{ij}(1-\alpha^\star_{ij})\sqrt{2\pi nV_{\alpha^\star_{ij}}(\rho_i\|\rho_j)}}e^{-nC(\rho_1,\dots,\rho_M)}.$$
--   Then $\mathrm{Err}^\star(p_1\rho_1^{\otimes n},\dots,p_M\rho_M^{\otimes n})\asymp S(n)$ up to the factor $8|\mathcal I^\star|$, with the constants of the proof. That is, for every $\delta>0$ and all large $n$:
--   $$\big(\tfrac{1}{2|\mathcal I^\star|}-\delta\big)S(n)\le\mathrm{Err}^\star\le(4+\delta)S(n).$$
--
--   Differences from the source:
--   - encoding: trace-class operators and Tr on a separable Hilbert space; Tr of a real quantity → published IsModulusTraceClass and basisOperatorTrace (scalar field ℂ); real quantities as the real part of the trace; reason: the basis trace is the trace on trace-class operators and is basis independent; every trace compared is real; same instances
--   - encoding: Nussbaum–Szkoła distributions of each pair (ρ_i, ρ_j) → nsP (a i) (u i) (u j), nsQ (u i) (a j) (u j) for arbitrary complete orthonormal eigenbases u i (one index type), every choice; reason: all Hilbert bases of H have the same cardinality; the quantities used are basis independent
--   - encoding: n copies ρ^{⊗n} on the Hilbert tensor power H^{⊗n} → n = k + 1 with the published HayashiHoeffding.opTensorPow ρ k = ρ^{⊗(k+1)} on tensorPow H k; reason: the published tensor power is the completed Hilbert tensor product; only large n matters in an asymptotic statement; same instances
--   - encoding: (91a) P ⊥̸ Q and (91b) P ∝̸ Q on the common support → NonOrthogonal P Q (some point with P > 0 and Q > 0) and NonDegenerate P Q (log(P/Q) takes two different values on the common support); reason: literal transcriptions of the two conditions; same instances
--   - reading: (P, Q) are non-lattice (not defined in the paper) → NonLattice P Q: the values log(P/Q) on the common support {P > 0, Q > 0} lie in no lattice a + hℤ with h > 0; reason: the standard Cramér non-lattice condition for the log-likelihood ratio, the only random variable whose law enters the strong large deviation theorem used in the proof
--   - reading: (91d) d/dα log Tr[ρ^α σ^{1−α}] at 0⁺ is < 0 and at 1⁻ is > 0 → Interiority ρ σ: some α ∈ (0,1) has Tr[ρ^α σ^{1−α}] < Tr[ρ⁰ σ], and some α ∈ (0,1) has Tr[ρ^α σ^{1−α}] < Tr[ρ σ⁰]; reason: ψ(α) = log Tr[ρ^α σ^{1−α}] is convex on [0,1] and continuous at the endpoints with ψ(0) = log Tr[ρ⁰σ], ψ(1) = log Tr[ρσ⁰]; for such ψ, ψ′(0⁺) < 0 iff ψ(α) < ψ(0) for some α, and likewise at 1 (derivatives −∞, +∞ included); avoids Lean derivative junk values
--   - reading: I⋆ := {(i,j) : C(ρ_i,ρ_j) = C(ρ_1,…,ρ_M)} (97) → unordered pairs i < j with C(ρ_i,ρ_j) = C(ρ_1,…,ρ_M); reason: the proof sums over i < j in (102)–(105), and the stated factor 8|I⋆| = 4 / (1/(2|I⋆|)) counts each pair once; ordered pairs would double every term and change the factor
--   - reading: ≍ up to the factor 8|I⋆| → for every δ > 0, eventually (1/(2|I⋆|) − δ) S(n) ≤ Err⋆ ≤ (4 + δ) S(n); reason: the constants are those of the proof: (102)–(103) with max ≥ average gives 1/(2|I⋆|), and (104)–(105) gives 4; their ratio is the stated factor, and the bounds imply the bare ≍
--   - encoding: α⋆_ij ∈ (0,1) satisfying (99) C(ρ_i,ρ_j) = C(ρ_1,…,ρ_M) = (1 − α⋆_ij) D_{α⋆_ij}(ρ_i‖ρ_j) → binders αs i j ∈ (0,1) with multiChernoff ρ = (1 − αs i j) · petzDiv (ρ i) (ρ j) (αs i j) for every (i,j) ∈ I⋆; reason: the first equality of (99) is the definition of I⋆; under (91) the solution is unique (Fact 5.1)
--   - encoding: V_{α⋆_ij}(ρ_i‖ρ_j) and e^{−nC(ρ_1,…,ρ_M)} → tiltedVar of the pair's Nussbaum–Szkoła distributions and Real.exp(−n · C.toReal); reason: C is finite because the dominant pairs are non-orthogonal (91a)
-- source:
--   arXiv:2606.06246v1, Theorem 5.4, p. 14

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_1a.hex_73.Def_HayashiHoeffding_opTensorPow
import Definitions.hex_cf.hex_ef.Def_MultiQHT_Operators
import Definitions.hex_a8.hex_bc.Def_MultiQHT_Divergences

open QAlgorithms.Papers.Independent.Next46.P02 Filter

/-!
Theorem 5.4 of H.-C. Cheng and P.-C. Liu, arXiv:2606.06246v1, p. 14 (almost-exact asymptotics
for multiple hypothesis testing), on a separable, possibly infinite-dimensional Hilbert space.

* An ensemble `(p_i, ρ_i)_{i=1}^M` with priors `p_i ∈ (0, 1)` summing to `1` (Section 1); this
  forces `M ≥ 2`.
* `u i`, `a i`: arbitrary complete orthonormal eigenbases of the `ρ_i` (one index type `ι`); the
  Nussbaum–Szkoła distributions of `(ρ_i, ρ_j)` are `nsP (a i) (u i) (u j)`, `nsQ (u i) (a j) (u j)`.
* The dominant index set (97) is read as unordered pairs `i < j` (`Istar`).
* `α⋆_ij ∈ (0, 1)` is given with its defining property (99) for every `(i, j) ∈ I⋆`
  (`C(ρ_1, …, ρ_M) = (1 − α⋆_ij) D_{α⋆_ij}(ρ_i‖ρ_j)`; the first equality of (99) is the definition of `I⋆`).
* `n = k + 1` copies. "`≍` up to the factor `8|I⋆|`" is stated with the constants of the proof
  ((102)–(105)): eventually `(1/(2|I⋆|) − δ) S(n) ≤ Err⋆ ≤ (4 + δ) S(n)` for every `δ > 0`.
-/

namespace MultiQHT

/-- Theorem 5.4 (98): `Err⋆(p_1ρ_1^{⊗n}, …, p_Mρ_M^{⊗n}) ≍ Σ_{(i,j) ∈ I⋆} p_i^{α⋆_ij} p_j^{1−α⋆_ij} /
(α⋆_ij(1 − α⋆_ij) √(2πnV_{α⋆_ij}(ρ_i‖ρ_j))) · e^{−nC(ρ_1, …, ρ_M)}` up to the factor `8|I⋆|`, with
lower constant `1/(2|I⋆|)` and upper constant `4`. -/
theorem theorem_5_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : ℕ}
    (ρ : Fin M → H →L[ℂ] H) (hρ : ∀ i, HayashiHoeffding.IsDensityOp (ρ i))
    (p : Fin M → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (hpsum : ∑ i, p i = 1)
    {ι : Type*} (u : Fin M → HilbertBasis ι ℂ H) (a : Fin M → ι → ℝ)
    (hu : ∀ i, IsEigenbasis (ρ i) (u i) (a i))
    (hcr : ∀ ij ∈ (pairsLT M).filter
        (fun ij => chernoffDist (ρ ij.1) (ρ ij.2) = multiChernoff ρ),
      CramerSymm (ρ ij.1) (ρ ij.2) (nsP (a ij.1) (u ij.1) (u ij.2)) (nsQ (u ij.1) (a ij.2) (u ij.2)))
    (αs : Fin M → Fin M → ℝ)
    (hαs : ∀ ij ∈ (pairsLT M).filter
        (fun ij => chernoffDist (ρ ij.1) (ρ ij.2) = multiChernoff ρ),
      αs ij.1 ij.2 ∈ Set.Ioo (0 : ℝ) 1 ∧
        multiChernoff ρ = ((1 - αs ij.1 ij.2 : ℝ) : EReal) * petzDiv (ρ ij.1) (ρ ij.2) (αs ij.1 ij.2)) :
    let Istar := (pairsLT M).filter (fun ij => chernoffDist (ρ ij.1) (ρ ij.2) = multiChernoff ρ)
    let S : ℕ → ℝ := fun n =>
      ∑ ij ∈ Istar,
        p ij.1 ^ αs ij.1 ij.2 * p ij.2 ^ (1 - αs ij.1 ij.2) /
            (αs ij.1 ij.2 * (1 - αs ij.1 ij.2) *
              Real.sqrt (2 * Real.pi * n *
                tiltedVar (αs ij.1 ij.2) (nsP (a ij.1) (u ij.1) (u ij.2))
                  (nsQ (u ij.1) (a ij.2) (u ij.2)))) *
          Real.exp (-(n * (multiChernoff ρ).toReal))
    (∀ δ > 0, ∀ᶠ k : ℕ in atTop,
        (1 / (2 * (Istar.card : ℝ)) - δ) * S (k + 1) ≤
          errStar (fun i => (p i : ℂ) • HayashiHoeffding.opTensorPow (ρ i) k)) ∧
      (∀ δ > 0, ∀ᶠ k : ℕ in atTop,
        errStar (fun i => (p i : ℂ) • HayashiHoeffding.opTensorPow (ρ i) k) ≤
          (4 + δ) * S (k + 1)) := by sorry

end MultiQHT
