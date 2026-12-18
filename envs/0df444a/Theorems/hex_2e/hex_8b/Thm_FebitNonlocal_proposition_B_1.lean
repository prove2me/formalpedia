-- Prove2me | Theorems.hex_2e.hex_8b.Thm_FebitNonlocal_proposition_B_1
-- name    : FebitNonlocal.proposition_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:11:14.326489+00:00
-- url     : https://prove2.me/theorems/2e8b855f-1632-5e1e-affa-a30c606cbfa6
-- title:
--   Proposition B.1 — coarse-grained distributions (B.9), (B.11) and conditional distributions (B.10), (B.12) of the fermionic and the qubit strategy
-- statement:
--   For all measurement coefficients $u^\pm_{i,x},v^\pm_{i,x}$ satisfying (B.8) and all qubit phases $\varphi_\alpha,\varphi_\beta,\varphi_\gamma$, let $P^l_f$ be the distribution of the fermionic strategy (B.4), (B.6) and $P^l_b$ that of the qubit strategy (B.5), (B.7) in wiring $l$. Then:
--
--   1. after coarse graining $1_\pm\mapsto1$, $P^l_f$ and $P^l_b$ do not depend on the inputs, for every $l\in\{ABC,ACB,AB,AC,BC\}$;
--   2. for $l\in\{ABC,ACB\}$ the coarse-grained distributions are (B.9): $P(2,1,0)=P(2,0,1)=P(1,2,0)=P(0,2,1)=P(0,1,2)=P(1,0,2)=1/8$, $P(1,1,1)=1/4$, and $0$ otherwise;
--   3. for $l\in\{ABC,ACB\}$ the event $\bar a\in\{1_\pm\}^3$ has probability $1/4$ for every $\bar x$, and (B.10)
--   $$P^l_f(\bar a\mid\bar a\in\{1_\pm\}^3,\bar x)=\tfrac12\Big|\prod_iu^{s_i}_{i,x_i}+\prod_iv^{s_i}_{i,x_i}\Big|^2,\qquad P^l_b(\bar a\mid\bar a\in\{1_\pm\}^3,\bar x)=\tfrac12\Big|\prod_iu^{s_i}_{i,x_i}+e^{i(\varphi_\alpha+\varphi_\beta+\varphi_\gamma)}\prod_iv^{s_i}_{i,x_i}\Big|^2,$$
--   where $\bar a=(1_{s_A},1_{s_B},1_{s_C})$;
--   4. for the two-party loop $l$ on $V_l=\{i,j\}$ (the third party gets its own half back), the coarse-grained marginal on $V_l$ is (B.11): $P(1,1)=1/2$, $P(2,0)=P(0,2)=1/4$, $0$ otherwise; the event $(a_i,a_j)\in\{1_\pm\}^2$ has probability $1/2$, and (B.12)
--   $$P^l_f(\bar a_{V_l}\mid\bar a_{V_l}\in\{1_\pm\}^2,\bar x)=\tfrac12\big|u^{s_i}_{i,x_i}u^{s_j}_{j,x_j}-v^{s_i}_{i,x_i}v^{s_j}_{j,x_j}\big|^2,\qquad P^l_b(\cdots)=\tfrac12\big|u^{s_i}_{i,x_i}u^{s_j}_{j,x_j}+e^{i(\varphi_i+\varphi_j)}v^{s_i}_{i,x_i}v^{s_j}_{j,x_j}\big|^2,$$
--   with $\varphi_i,\varphi_j$ the phases of the two sources in the loop ($E_l$).
--
--   Differences from the source:
--   - reading: conditional distributions P(ā | ā ∈ {1±}^{|V|}, x̄) → the probability of the conditioning event is stated (1/4, resp. 1/2) and the conditional probability is the ratio P(ā, x̄)/P(event, x̄); reason: the conditioning event has positive probability; this is the definition of the conditional probability (E.13)
--   - reading: "the probability distributions are independent of the inputs" after coarse graining → for each wiring, the coarse-grained probability of every token vector k is the same for any two inputs x, x′; reason: the coarse-grained distribution as a function of the inputs
--   - encoding: (B.9)/(B.11) listed values and "0 if the token sum differs" → the coarse-grained probability equals a table that is 1/8, 1/4 (resp. 1/2, 1/4) on the listed vectors and 0 on every other vector of ℕ³ (resp. ℕ²); reason: vectors with token sum 3 (resp. 2) that are not listed (e.g. (3,0,0)) cannot occur (each party reports at most 2 tokens); the listed values are unchanged
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: fermionic Fock space of the modes α_R, α_L, β_R, β_L, γ_R, γ_L with CAR (A.12), wedge-product state (E.1), even local projectors (B.6) → Jordan–Wigner matrices on configurations Fin (2N) → Bool, mode order 0_R < 0_L < 1_R < ⋯ (`ann`, `cre`, `numOp`, `fermiState`, `fermiProj`); P^σ_f(a|x) = Re (ψ| Π₀ ⋯ Π_{N-1} |ψ); reason: the Jordan–Wigner matrices satisfy the CAR; every local projector is even, so P_f does not depend on the mode order (checked numerically, numerics/check2.py)
-- source:
--   arXiv:2606.12363v1, Proposition B.1, pp. 19-20

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_5f.hex_7e.Def_FebitNonlocal_Fermion

namespace FebitNonlocal

/-- **Proposition B.1** (arXiv:2606.12363v1, pp. 19-20). For all coefficients satisfying (B.8)
and all qubit phases `φ`, with `P_f = fermiProb c` (fermionic strategy (B.4), (B.6)) and
`P_b = (qubitStrategy φ c).prob` (qubit strategy (B.5), (B.7)):
(i) after coarse graining `1± ↦ 1` the distributions do not depend on the inputs;
(ii) for `l ∈ {ABC, ACB}` they are the token-counting distribution (B.9);
(iii) for `l ∈ {ABC, ACB}`, the event `ā ∈ {1±}³` has probability `1/4` and
`P_f(ā | ā ∈ {1±}³, x̄) = ½|∏ u^{sᵢ}_{i,xᵢ} + ∏ v^{sᵢ}_{i,xᵢ}|²`,
`P_b(ā | ā ∈ {1±}³, x̄) = ½|∏ u^{sᵢ}_{i,xᵢ} + e^{i(φ_α+φ_β+φ_γ)} ∏ v^{sᵢ}_{i,xᵢ}|²` (B.10);
(iv) for the two-party loop `l` on `V_l = {i, j}` (`σ = swap i j`), the coarse-grained marginal
is (B.11), the event `(aᵢ, aⱼ) ∈ {1±}²` has probability `1/2` and
`P_f(āᵥ | āᵥ ∈ {1±}², x̄) = ½|uᵢuⱼ − vᵢvⱼ|²`,
`P_b(āᵥ | āᵥ ∈ {1±}², x̄) = ½|uᵢuⱼ + e^{i(φᵢ+φⱼ)} vᵢvⱼ|²` (B.12). -/
theorem proposition_B_1 (c : Coeffs 3) (hc : c.SatisfiesB8) (φ : Fin 3 → ℝ) :
    -- (i) input independence of the coarse-grained distributions
    (∀ σ ∈ wirings3, ∀ (k : Fin 3 → ℕ) (x x' : Fin 3 → Fin 2),
      coarseOn (fermiProb c σ) Finset.univ k x = coarseOn (fermiProb c σ) Finset.univ k x' ∧
      coarseOn ((qubitStrategy φ c).prob σ) Finset.univ k x =
        coarseOn ((qubitStrategy φ c).prob σ) Finset.univ k x') ∧
    -- (ii) (B.9)
    (∀ σ ∈ ({wABC, wACB} : Finset (Equiv.Perm (Fin 3))), ∀ (k : Fin 3 → ℕ) (x : Fin 3 → Fin 2),
      coarseOn (fermiProb c σ) Finset.univ k x = threeLoopTokens k ∧
      coarseOn ((qubitStrategy φ c).prob σ) Finset.univ k x = threeLoopTokens k) ∧
    -- (iii) (B.10)
    (∀ σ ∈ ({wABC, wACB} : Finset (Equiv.Perm (Fin 3))), ∀ (s : Fin 3 → Bool) (x : Fin 3 → Fin 2),
      oneEventOn (fermiProb c σ) Finset.univ x = 1 / 4 ∧
      oneOutcomeOn (fermiProb c σ) Finset.univ s x / oneEventOn (fermiProb c σ) Finset.univ x =
        1 / 2 * ‖∏ i, c.u i (x i) (s i) + ∏ i, c.v i (x i) (s i)‖ ^ 2 ∧
      oneEventOn ((qubitStrategy φ c).prob σ) Finset.univ x = 1 / 4 ∧
      oneOutcomeOn ((qubitStrategy φ c).prob σ) Finset.univ s x /
          oneEventOn ((qubitStrategy φ c).prob σ) Finset.univ x =
        1 / 2 * ‖∏ i, c.u i (x i) (s i) +
          Complex.exp (Complex.I * ∑ θ, (φ θ : ℂ)) * ∏ i, c.v i (x i) (s i)‖ ^ 2) ∧
    -- (iv) (B.11), (B.12)
    (∀ i j : Fin 3, i ≠ j → ∀ x : Fin 3 → Fin 2,
      (∀ k : Fin 3 → ℕ,
        coarseOn (fermiProb c (Equiv.swap i j)) {i, j} k x = twoLoopTokens (k i) (k j) ∧
        coarseOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} k x =
          twoLoopTokens (k i) (k j)) ∧
      ∀ s : Fin 3 → Bool,
        oneEventOn (fermiProb c (Equiv.swap i j)) {i, j} x = 1 / 2 ∧
        oneOutcomeOn (fermiProb c (Equiv.swap i j)) {i, j} s x /
            oneEventOn (fermiProb c (Equiv.swap i j)) {i, j} x =
          1 / 2 * ‖c.u i (x i) (s i) * c.u j (x j) (s j) -
            c.v i (x i) (s i) * c.v j (x j) (s j)‖ ^ 2 ∧
        oneEventOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} x = 1 / 2 ∧
        oneOutcomeOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} s x /
            oneEventOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} x =
          1 / 2 * ‖c.u i (x i) (s i) * c.u j (x j) (s j) +
            Complex.exp (Complex.I * ((φ i : ℂ) + φ j)) *
              (c.v i (x i) (s i) * c.v j (x j) (s j))‖ ^ 2) := by sorry

end FebitNonlocal
