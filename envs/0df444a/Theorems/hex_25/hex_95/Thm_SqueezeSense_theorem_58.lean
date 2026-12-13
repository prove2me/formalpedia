-- Prove2me | Theorems.hex_25.hex_95.Thm_SqueezeSense_theorem_58
-- name    : SqueezeSense.theorem_58
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:53.107269+00:00
-- url     : https://prove2.me/theorems/2595d1d4-fd27-5c46-a91b-11fbd2eb5a98
-- title:
--   Theorem 58 — the Table V protocol for CV Hypothesis Testing, and the converse
-- statement:
--   Let $T\in\mathbb N_+$, $z\ge1$ and let $p\neq q$ be distributions on $\{0,1\}^T$.
--   1. The algorithm of Table V is a Gaussian protocol with squeezing bounded by $z$ that solves the CV Hypothesis Testing problem between $p$ and $q$ with success probability at least $2/3$, using sensing time
--   $$T_{\mathrm{sensing}}\le\frac{12T}{(1-e^{-z^2/4})^{2T}\|p-q\|_1^2}\qquad\text{(J2)}.$$
--   2. In particular, if $z=\omega(\sqrt{\log T})$ and $\|p-q\|_1$ is at least inverse-polynomial in $T$, the sensing time is polynomial in $T$.
--   3. Conversely, for every squeezing bound $z\ge1$ and every pulse shape, every Gaussian protocol with squeezing bounded by $z$ that solves the CV Hypothesis Testing problem between $p$ and $q$ within sensing time $T_{\mathrm{sensing}}$ accesses
--   $$\Big\lceil\frac{T_{\mathrm{sensing}}}{T}\Big\rceil\ge\frac{\log(9/8)}{2\log\big(1/(1-\tfrac12\|p-q\|_1)\big)}$$
--   blocks, so that if $\|p-q\|_1\le e^{-\alpha T}$ ($\alpha>0$) then $T_{\mathrm{sensing}}\ge T\big(\tfrac12\log(9/8)\,e^{\alpha T}-1\big)$, exponential in $T$. The same bound holds in the idealized limit $z\to\infty$ (exact readout of the sign patterns, i.e. classical hypothesis testing from $N$ i.i.d. samples): any test with success probability at least $2/3$ under both hypotheses needs
--   $$N\ge\frac{\log(9/8)}{2\log\big(1/(1-\tfrac12\|p-q\|_1)\big)},$$
--   so that if $\|p-q\|_1\le e^{-\alpha T}$ then $N\ge\tfrac12\log(9/8)\,e^{\alpha T}$.
--
--   Differences from the source:
--   - reading: single-mode Gaussian states, squeezing-free Gaussian unitaries and Gaussian measurements on the Fock space (App. B, E) → phase-space model: first moment and covariance matrix (vacuum covariance 1) updated by the rules (B20), (B22) and the signal displacement x̂ ↦ x̂ + ∫f (Eq. (2)); outcome laws (B36) for seeded measurements and (B43) for ideal homodyne, a homodyne outcome being recorded as (x, 0) ∈ ℝ²; reason: these rules are exactly what the paper uses for every Gaussian step (App. B, Lemma 23); every prepared state, control and measurement of Definition 11 is representable
--   - encoding: adaptive protocol whose choices are arbitrary functions of previous outcomes, with arbitrary classical (randomized) post-processing and an outcome-dependent number of experiments (Definition 11) → well-founded tree of experiments, coin nodes (internal randomness: a uniform sample of [0,1]², no sensing time) and stopping leaves carrying the answer; the adaptive choices are required to be measurable; reason: every finite run of an adaptive protocol is a branch of such a tree, any internal randomness is a measurable function of uniform draws, and measurability of decision rules is the field's standing convention (without it the success probability is undefined)
--   - reading: the final measurement is performed at time t₁ + … + t_N = T_sensing → every experiment ends by S, i.e. the protocol interacts with the signal only during [0, S]; reason: this is Definition 12's definition of the sensing time (access window [0, T_sensing]); a protocol that finishes earlier simply idles
--   - encoding: coefficients m_i, i ∈ ℕ+, with the i-th pulse on [i−1, i] → coefficients m i, i ∈ ℕ, with pulse i on [i, i+1]; reason: index shift by one; the same signals
--   - encoding: decision D̂ ∈ {P, Q} → Boolean answer, false = p and true = q; reason: naming of the two hypotheses
--   - reading: 'solves Problem 19' → each hypothesis p (answer false) and q (answer true) is identified with probability at least 2/3; reason: the success criterion of Problem 19 (worst case over the two hypotheses)
--   - reading: z = ω(√log T), z = o(√log T), sensing/computational time poly(T), exp(T^{1−o(1)}) → squeezing schedule z : ℕ → [1, ∞); z(T)/√(log T) → ∞ resp. → 0; poly(T) as ∃ k, C with the time ≤ C·T^k for every T ≥ 1; exp(T^{1−o(1)}) as ∃ ε(T) → 0 and T₀ with T_sensing ≥ exp(T^{1−ε(T)}) for all T ≥ T₀; reason: standard meaning of the asymptotic notation, made explicit
--   - reading: 'conversely, if ‖p − q‖₁ is exponentially small in T, the minimum sensing time … is exponential in T, even in the idealized limit z → ∞' → for every z ≥ 1 and every Gaussian protocol solving the problem within S, ⌈S/T⌉ ≥ log(9/8)/(2 log(1/(1 − ½‖p − q‖₁))), and S ≥ T(½ log(9/8) e^{αT} − 1) whenever ‖p − q‖₁ ≤ e^{−αT} with α > 0; the idealized limit is stated as the classical sample-complexity bound N ≥ log(9/8)/(2 log(1/(1 − ½‖p − q‖₁))) for tests on N exact i.i.d. sign samples, with N ≥ ½ log(9/8) e^{αT} when ‖p − q‖₁ ≤ e^{−αT}; reason: 'exponentially small' is read as ≤ e^{−αT} for a fixed α > 0, and the sensing-time bound is the paper's sample bound (pp. 123-124) applied to the ⌈S/T⌉ blocks a protocol with access window [0, S] can touch (the amplitudes b are independent of the hypothesis, so exact sign readout is at least as informative as any protocol, p. 124)
--   - encoding: a classical test on N samples → a function δ(x₁, …, x_N) ∈ [0, 1] (probability of answering q); success under p is E_{p^{⊗N}}[1 − δ], under q it is E_{q^{⊗N}}[δ]; reason: randomized tests on a finite sample space
-- source:
--   arXiv:2609.38678v1, Theorem 58, p. 119

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Theorem 58: (J2) for `T ≥ 1`, `z ≥ 1` and distinct `p`, `q` on `{0,1}^T`, the algorithm of
Table V is a Gaussian protocol with squeezing bounded by `z` that solves the CV Hypothesis Testing
problem with success probability at least `2/3` using sensing time
`T_sensing ≤ 12T / ((1 - e^{-z²/4})^{2T} ‖p - q‖₁²)`. In particular, if `z = ω(√log T)` and
`‖p - q‖₁ ≥ 1/poly(T)`, the sensing time is polynomial in `T`. Conversely, for every squeezing
bound `z ≥ 1`, every Gaussian protocol solving the problem within sensing time `S` reads
`⌈S/T⌉ ≥ log(9/8) / (2 log(1/(1 - ½‖p - q‖₁)))` blocks, so `‖p - q‖₁ ≤ e^{-αT}` forces
`S ≥ T((log(9/8)/2) e^{αT} - 1)`; and in the idealized limit `z → ∞` (exact readout of the sign
patterns), every classical test between `p^{⊗N}` and `q^{⊗N}` correct with probability at least
`2/3` under each hypothesis needs `N ≥ log(9/8) / (2 log(1/(1 - ½‖p - q‖₁)))`; hence
`‖p - q‖₁ ≤ e^{-αT}` forces `N ≥ (log(9/8)/2) e^{αT}`. -/
theorem theorem_58 :
    (∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ p q : PMF (Fin T → Bool), p ≠ q →
      ∀ (φ : ℝ → ℝ), IsPulseShape φ →
        IsGaussProtocol z ((nTableV z p q * T : ℕ) : ℝ) (pulsedSig φ) (tableV z p q) ∧
          Solves19 T (pulsedSig φ) p q (tableV z p q) ∧
          ((nTableV z p q * T : ℕ) : ℝ) ≤
            12 * T / ((1 - Real.exp (-z ^ 2 / 4)) ^ (2 * T) * l1Dist p q ^ 2)) ∧
    (∀ (zf : ℕ → ℝ), (∀ T, 1 ≤ zf T) →
      Filter.Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) Filter.atTop Filter.atTop →
      ∀ (p q : (T : ℕ) → PMF (Fin T → Bool)), (∀ T : ℕ, 1 ≤ T → p T ≠ q T) →
      (∃ K a : ℝ, 0 < K ∧ ∀ T : ℕ, 1 ≤ T → 1 / (K * (T : ℝ) ^ a) ≤ l1Dist (p T) (q T)) →
      ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T →
        ((nTableV (zf T) (p T) (q T) * T : ℕ) : ℝ) ≤ C * (T : ℝ) ^ k) ∧
    (∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ p q : PMF (Fin T → Bool), p ≠ q →
      ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree Bool),
        IsGaussProtocol z S (pulsedSig φ) G → Solves19 T (pulsedSig φ) p q G →
        Real.log (9 / 8) / (2 * Real.log (1 / (1 - l1Dist p q / 2))) ≤ (⌈S / T⌉ : ℝ) ∧
          ∀ α : ℝ, 0 < α → l1Dist p q ≤ Real.exp (-α * T) →
            (T : ℝ) * (Real.log (9 / 8) / 2 * Real.exp (α * T) - 1) ≤ S) ∧
    (∀ (T : ℕ) (p q : PMF (Fin T → Bool)), p ≠ q → ∀ (N : ℕ)
      (δ : (Fin N → Fin T → Bool) → ℝ), (∀ x, 0 ≤ δ x ∧ δ x ≤ 1) →
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x) →
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x →
      Real.log (9 / 8) / (2 * Real.log (1 / (1 - l1Dist p q / 2))) ≤ N) ∧
    (∀ (α : ℝ), 0 < α → ∀ (T : ℕ) (p q : PMF (Fin T → Bool)), p ≠ q →
      l1Dist p q ≤ Real.exp (-α * T) → ∀ (N : ℕ) (δ : (Fin N → Fin T → Bool) → ℝ),
      (∀ x, 0 ≤ δ x ∧ δ x ≤ 1) →
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x) →
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x →
      Real.log (9 / 8) / 2 * Real.exp (α * T) ≤ N) := by sorry

end SqueezeSense
