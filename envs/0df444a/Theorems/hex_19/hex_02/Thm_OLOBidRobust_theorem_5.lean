-- Prove2me | Theorems.hex_19.hex_02.Thm_OLOBidRobust_theorem_5
-- name    : OLOBidRobust.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:59.322821+00:00
-- url     : https://prove2.me/theorems/19022f9d-bb62-5cd2-95c8-748011236a4d
-- title:
--   Theorem 5 — Algorithm 2 with an OLO algorithm of regret g(T, K): regret and revenue bounds with C√(T log(T/δ)) w.p. ≥ 1 − δ (corrected: α(t, δ/T), T ≥ 2)
-- statement:
--   Theorem 5. There is an absolute constant $C>0$ such that the following holds. Let $K\ge1$, $0<\varepsilon\le1/K$, $F$ an absolutely continuous CDF on $[0,1]$, $T\ge2$, $\delta\in(0,1)$, and ALG a deterministic OLO algorithm over $\Delta_{K+1}$ with regret at most $g(T,K)$ against utilities of $\ell_\infty$-norm at most 1. Let $V_1,\dots,V_T$ be i.i.d. with CDF $F$ and run Algorithm 2 with $\hat F_t$ built from $V_1,\dots,V_t$ with $\alpha(t,\delta/T)$; write $s_t$, $q_t$ and $g_t=\nabla u(q_t\mid\hat F_t,h_t)$. With probability at least $1-\delta$, for every competing-bid sequence $h_1,\dots,h_T$:
--   $\sup_s\sum_tu(s\mid F,h_t)-\sum_tu(s_t\mid F,h_t)\le\max_{q\in Q}\sum_t\langle g_t,q-q_t\rangle+C\sqrt{T\log(T/\delta)}\le g(T,K)+C\sqrt{T\log(T/\delta)}$, and, with $q^0=(1,0,\dots,0)$,
--   $\sum_t\mathrm{Rev}(s_t\mid F,h_t)\le\mathrm{Myer}(F)\,T+\sum_t\langle g_t,q^0-q_t\rangle+C\sqrt{T\log(T/\delta)}\le\mathrm{Myer}(F)\,T+g(T,K)+C\sqrt{T\log(T/\delta)}$.
--
--   Differences from the source:
--   - correction: Algorithm 2 line 4 builds F̂_t 'as shown in (7)', i.e. with α(t, δ) → alg2HatF uses α(t, δ/T); reason: the proof (p. 18, PDF 20) takes a union bound over t ∈ [T] and uses α(t, δ/T) = √(log(2T/δ)/(2t)) + 1/(2t); with α(t, δ) the good events of Lemma 3 hold simultaneously only with probability 1 − Tδ
--   - correction: Algorithm 2's input T ≥ 1 with an O(√(T log(T/δ))) term → T ≥ 2; reason: false at T = 1 for every C: α(1, δ) ≥ √(log 2 / 2) + 1/2 > 1, so F̂_1 ≡ 1 on [0,1], F̂_1⁻ ≡ 0 and s_1 bids b_K on (0,1]; with K = 1, ε = 1, F uniform, h_1 = b_0 and an ALG whose first play is q_1 = (1, 0), the regret is 1 while max_q ⟨g_1, q − q_1⟩ = 0, and C√(log(1/δ)) < 1 for δ > e^{−1/C²}; for T ≥ 2, log(T/δ) ≥ log 2 and the proof's constants give C = 48; excluded case: T = 1
--   - reading: O(√(T log(T/δ))) → C·√(T log(T/δ)) for one absolute constant C > 0 chosen before K, ε, F, T, δ, ALG and g; reason: the proof's constants are explicit and independent of the instance
--   - reading: 'with probability at least 1 − δ' around expectations over h_t, stated separately for the regret and the revenue → one event G of the sample law μ^{⊗T} with probability ≥ 1 − δ on which all four inequalities hold for every competing-bid sequence (pathwise in h); reason: the values enter only through F̂_t; the proof establishes the bounds on one good event for every sequence h, which implies the printed statements for nature's choice of h
--   - encoding: F̃_t for distinct samples in (0,1) (assumed w.l.o.g., p. 15) → Algorithm 2 is total: tildeF is the uniform CDF on degenerate samples; reason: a μ^{⊗T}-null set for absolutely continuous F; G may exclude it
--   - encoding: an OLO algorithm ALG over Δ_{K+1} that has regret g(T, K) against bounded utilities (ℓ∞-norm ≤ 1) → ALG : OLOAlg K, a deterministic map from the list of past gain vectors to Δ_{K+1}, with HasRegretBound ALG T (g T K): for every g_1..g_T with |g_t j| ≤ 1, ∑_t ⟨g_t, q − q_t⟩ ≤ g(T, K) for every q ∈ Δ_{K+1}; reason: a deterministic learner's guarantee against every fixed sequence covers adaptive sequences; utility maximization as in Section 2.2
--   - encoding: Regret (2): max over all strategies s(·) → supremum over all measurable s : ℝ → Fin (K+1); reason: the expected utility of a strategy is only defined for measurable ones; utilities are bounded, so the supremum is finite
--   - encoding: s_q: b_0 on [0, F⁻(q_1)], b_i on (F⁻(∑_{ℓ≤i} q_ℓ), F⁻(∑_{ℓ≤i+1} q_ℓ)] for i ∈ [K] → sQ F q v = the largest i with F⁻(∑_{ℓ≤i} q_ℓ) < v (0 if none), which also bids b_K on (F⁻(∑_{ℓ≤K} q_ℓ), 1]; reason: the printed intervals stop at F⁻(1), which may be < 1, so s_q must be extended; the extension is Algorithm 2's convention (p. 14) and changes s_q only on an F-null set
--   - encoding: Myer(F) = max_{r ∈ [0,1]} r(1 − F(r)) (p. 6) → Myer F = sSup {r(1 − F r) | r ∈ [0,1]}; reason: the set is nonempty and bounded; the supremum is the maximum whenever F is continuous (the source's standing assumption), and it is what the proof of Theorem 2 needs for distributions with atoms
--   - encoding: a value distribution with CDF F : [0,1] → [0,1] → a probability measure μ on ℝ with μ([0,1]) = 1 and F = ProbabilityTheory.cdf μ; expectations E_{v∼F} are Bochner integrals against μ; reason: every distribution on [0,1] is such a measure and its CDF determines it
--   - encoding: ∇_q u(q | F, b_i) as printed in Lemma 2 item 2 (0 for j ≤ i, F⁻(∑_{ℓ≤i} q_ℓ) − b_{j−1} for j ≥ i+1) → gradQ F ε q i, defined by that formula (Lean coordinate m: 0 if m < i, else genInv F (psum q i) − b_m); reason: the printed vector is the pullback of ∇_p u through M_{Q→P} and is used as such in Algorithms 1-2 and Appendix D; it is not the Euclidean gradient of (5), so it is defined by its formula
--   - encoding: q⁰ = (1, 0, …, 0) → Pi.single 0 1; reason: the same vector
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Theorem 5, p. 14 (PDF 16-17); proof, pp. 18-20 (PDF 20-22)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model
import Definitions.hex_b9.hex_bd.Def_OLOBidRobust_Known
import Definitions.hex_3c.hex_77.Def_OLOBidRobust_Unknown

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Theorem 5, arXiv:2602.12253v2, p. 14 (PDF 16-17), with `O(·)` as an absolute constant `C` and
Algorithm 2 run with `α(t, δ/T)` (as in the proof, p. 18). There is `C > 0` such that: for bids
`b_i = i ε` (`K ≥ 1`, `0 < ε ≤ 1/K`), an absolutely continuous value distribution `μ` on `[0, 1]`
with CDF `F`, `T ≥ 2`, `δ ∈ (0, 1)` and an OLO algorithm `ALG` over `Δ_{K+1}` with regret at most
`g(T, K)` against utilities of `ℓ_∞`-norm at most `1`, if `V_1, …, V_T` are i.i.d. with law `μ`, then
with probability at least `1 − δ` (an event `G`), for every competing-bid sequence `h_1, …, h_T`,
Algorithm 2 (strategies `s_t`, plays `q_t`, feedback `g_t = ∇u(q_t | F̂_t, h_t)`) satisfies
`max_s ∑_t u(s | F, h_t) − ∑_t u(s_t | F, h_t) ≤ max_{q ∈ Q} ∑_t ⟨g_t, q − q_t⟩ + C √(T log(T/δ))`
`≤ g(T, K) + C √(T log(T/δ))` and, with `q⁰ = (1, 0, …, 0)`,
`∑_t Rev(s_t | F, h_t) ≤ Myer(F) T + ∑_t ⟨g_t, q⁰ − q_t⟩ + C √(T log(T/δ))`
`≤ Myer(F) T + g(T, K) + C √(T log(T/δ))`. -/
theorem theorem_5 :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : ℕ) (ε : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (T : ℕ) (δ : ℝ)
      (ALG : OLOAlg K) (g : ℕ → ℕ → ℝ),
      1 ≤ K → 0 < ε → ε ≤ 1 / K → μ (Icc 0 1) = 1 → μ ≪ volume →
      2 ≤ T → 0 < δ → δ < 1 → HasRegretBound ALG T (g T K) →
      ∃ G : Set (Fin T → ℝ), MeasurableSet G ∧
        ENNReal.ofReal (1 - δ) ≤ Measure.pi (fun _ : Fin T => μ) G ∧
        ∀ V ∈ G, ∀ hs : Fin T → Fin (K + 1),
          (⨆ s : {s : Strategy K // Measurable s}, ∑ t, uSb μ ε s.1 (hs t))
              - ∑ t, uSb μ ε (alg2Strat ε ALG δ V hs t) (hs t) ≤
            (⨆ q : QSet K, ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
                (q.1 j - alg2Q ε ALG δ V hs t j))
              + C * Real.sqrt (T * Real.log (T / δ)) ∧
          (⨆ q : QSet K, ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
                (q.1 j - alg2Q ε ALG δ V hs t j))
              + C * Real.sqrt (T * Real.log (T / δ)) ≤
            g T K + C * Real.sqrt (T * Real.log (T / δ)) ∧
          ∑ t, RevSb μ ε (alg2Strat ε ALG δ V hs t) (hs t) ≤
            Myer (cdf μ) * T + ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
                ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - alg2Q ε ALG δ V hs t j)
              + C * Real.sqrt (T * Real.log (T / δ)) ∧
          Myer (cdf μ) * T + ∑ t, ∑ j, alg2Grad ε ALG δ V hs t j *
                ((Pi.single 0 1 : Fin (K + 1) → ℝ) j - alg2Q ε ALG δ V hs t j)
              + C * Real.sqrt (T * Real.log (T / δ)) ≤
            Myer (cdf μ) * T + g T K + C * Real.sqrt (T * Real.log (T / δ)) := by sorry

end OLOBidRobust
