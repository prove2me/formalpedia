-- Prove2me | Theorems.hex_12.hex_55.Thm_TestingEstimation_Dense_FF_transfer
-- name    : TestingEstimation.Dense.FF.transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:29.421745+00:00
-- url     : https://prove2.me/theorems/12550952-cdc4-5f65-85a0-054ff6c18af0
-- title:
--   From i.i.d. samples to uniform subsets for dense CSP values
-- statement:
--   Let $I$ be an ordered dense $k$-ary CSP on $n$ vertices with alphabet $A$ (finite, nonempty) and payoffs in $[0,1]$, and let $1\le m\le n$. Extend the payoffs to all $v\in[n]^k$ by $P(v;\zeta)=$ the payoff if $v$ is injective and $0$ otherwise. Then:
--   1. every sample value $\mathrm{Val}(U)$ is attained by some labeling of $U$;
--   2. $\mathbb E_{v\in[n]^k}P(v;\varphi\circ v)\le\mathrm{OPT}$ for every labeling $\varphi$;
--   3. (easy direction) $\mathrm{OPT}-k^2/m\le\mathbb E_U\mathrm{Val}(U)$ for a uniform $m$-subset $U$;
--   4. (i.i.d. transfer) there is a rule $\psi$ choosing labels of sample positions such that
--   $$\Big|\mathbb E_U\mathrm{Val}(U)-\mathbb E_{u\in[n]^m}\mathbb E_{i\in[m]^k}P\big(u\circ i;\psi(u)\circ i\big)\Big|\le\frac{m^2}{n};$$
--   5. for $k=1$, $\mathbb E_U\mathrm{Val}(U)=\mathrm{OPT}$.
--
--   Item 4 holds because an i.i.d. sample without collisions (probability at least $1-m^2/(2n)$) is a uniform $m$-subset in uniform order, on which the i.i.d. value with an optimal rule equals $\mathrm{Val}$.
--
--   **Formalization Note** $\mathrm{Val}(U)$ is `cspValue I U` (normalized by $|U|^k$ over injective tuples), $\mathbb E_U\mathrm{Val}(U)$ is `sampleValue I m`, OPT is `optimum I`.
-- source:
--   Carenini et al. (STOC 2027 #583), Theorem 3 (p. 16) normalization; BCCFM arXiv:2608.00203, proof of Theorem 3.3 and Claims A.1, A.2 (pp. 7, 26)

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

namespace TestingEstimation.Dense.FF

theorem transfer {n k : ℕ} {A : Type} [Fintype A] [Nonempty A] (I : DenseCSP n k A)
    (hI : PayoffsIn01 I) (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    let P : (Fin k → Fin n) → (Fin k → A) → ℝ := fun v ζ =>
      if h : Function.Injective v then I.payoff ⟨v, h⟩ ζ else 0
    (∀ U : Finset (Fin n), IsGreatest (Set.range (cspScore I U)) (cspValue I U)) ∧
    (∀ φ : Fin n → A, mean (fun v : Fin k → Fin n => P v (φ ∘ v)) ≤ optimum I) ∧
    optimum I - (k:ℝ) ^ 2 / m ≤ sampleValue I m ∧
    (∃ ψ : (Fin m → Fin n) → Fin m → A,
      |sampleValue I m - mean (fun u : Fin m → Fin n =>
          mean (fun i : Fin k → Fin m => P (u ∘ i) (ψ u ∘ i)))| ≤ (m:ℝ) ^ 2 / n) ∧
    (k = 1 → sampleValue I m = optimum I) := by sorry

end TestingEstimation.Dense.FF
