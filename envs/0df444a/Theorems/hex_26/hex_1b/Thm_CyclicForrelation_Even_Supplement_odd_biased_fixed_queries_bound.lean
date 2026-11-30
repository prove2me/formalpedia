-- Prove2me | Theorems.hex_26.hex_1b.Thm_CyclicForrelation_Even_Supplement_odd_biased_fixed_queries_bound
-- name    : CyclicForrelation.Even.Supplement.odd_biased_fixed_queries_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:57.20874+00:00
-- url     : https://prove2.me/theorems/261bbf35-9df1-5b8c-a9bc-15ce4f45d8ba
-- title:
--   Odd biased hard distribution: success $\le\tfrac7{12}+4\varepsilon\sqrt{(q/m)^m/N^{m-1}}$
-- statement:
--   Let $G=\mathbb F_2^n$, $N=2^n$, $H$ the normalized Hadamard matrix, $Q(x)=(-1)^{\sum_{i<j}x_ix_j}$, and $\chi_\eta$ the character with $\eta=1^n$ if $n\equiv1\pmod 4$ and $\eta=0$ otherwise. The odd lift of Construction 2 (proof of Theorem 8) takes the even tuple $g_1,\dots,g_{2m}$ of Construction 2 with final oracle $g_{2m}(y)=B(y)\prod_jA_j(y+t_j)$, multiplies $g_1$ and $g_{2m}$ by $Q$, and appends $f_{2m+1}=Q\chi_\eta$. Let $m\ge2$, $0<\varepsilon\le1/16$ with $N\varepsilon^2\ge3$. Draw uniform shifts $t$, masks $A$ and sign $\sigma$, and independent $B(y)$ with $\Pr[B(y)=b\mid\sigma]=\frac{1+8\varepsilon\sigma b}2$. For a fixed list $L$ of at most $q$ queries and any postprocessing $g$,
--   $$\Pr\big[|g(\text{answers on }L)-T_{2m+1}|\le\varepsilon\big]\le\frac7{12}+4\varepsilon\sqrt{\frac{(q/m)^m}{N^{m-1}}}.$$
--
--   **Formalization Note** Unnormalized: the sum over seeds $(t,A,B,\sigma)$ of the $B$-weight times the success indicator is bounded by the right side times $2\cdot\#\{(t,A)\}$.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 16, proof of Theorem 8, Eq. (25) (with the biased law of type (15) with mean $8\sigmaarepsilon$).

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Deterministic core of Eq. (25): under the odd lift of the biased hard distribution (uniform
shifts and masks, uniform σ, independent B(y) with mean 8σε), for a fixed list L of at most q
queries and any postprocessing g, the probability that g is ε-close to T_{2m+1} is at most
7/12 + 4ε √((q/m)^m / N^(m-1)), when ε ≤ 1/16 and Nε² ≥ 3. (Unnormalized: total weight 2·#(t,A).) -/
theorem odd_biased_fixed_queries_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hε16 : ε ≤ 1 / 16) (hεN : 3 ≤ (cubeSize n : ℝ) * ε ^ 2) (q : ℕ)
    (L : List (Fin (2 * m + 1) × Cube n)) (hL : L.length ≤ q) (g : List Bool → ℝ) :
    ∑ ω : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) × (Cube n → Bool) × Bool,
      (∏ y, (1 + 8 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if |g (L.map (fun p => oddPlantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (oddPlantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε then 1 else 0) ≤
      (7 / 12 + 4 * ε * Real.sqrt (((q : ℝ) / m) ^ m / (cubeSize n : ℝ) ^ (m - 1))) *
        (2 * (Fintype.card ((Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool)) : ℝ)) := by
  sorry

end CyclicForrelation.Even.Supplement
