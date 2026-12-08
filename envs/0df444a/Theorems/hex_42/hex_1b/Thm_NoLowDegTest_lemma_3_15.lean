-- Prove2me | Theorems.hex_42.hex_1b.Thm_NoLowDegTest_lemma_3_15
-- name    : NoLowDegTest.lemma_3_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:48.470885+00:00
-- url     : https://prove2.me/theorems/421bc248-01c1-523e-9f3c-e3241049df3e
-- title:
--   Lemma 3.15 (corrected: inner max → min; adds 2d₀ + 1 ≤ d) — every $\varepsilon$-tester for degree-$d$ phase states needs $\Omega(\max_r\min\{D_{d_0,q}(r),q^{m-r},q^{m/2}\})$ copies
-- statement:
--   Fix $\varepsilon<1-\pi/4$. There are $c>0$ and $m_0$, depending only on $\varepsilon$, such that for all $m\ge m_0$, every prime $q$ and all $d,d_0\in\mathbb N$ with $d_0\le\lfloor(m(q-1)-2)/2\rfloor$ and $2d_0+1\le d$, and every $0\le r\le m$: every $\varepsilon$-tester for $P_{\mathrm{RM}_q[m,d]}$ uses at least $c\cdot\min\{D_{d_0,q}(r),q^{m-r},q^{m/2}\}$ copies. Hence every such tester requires $\Omega(\max_{0\le r\le m}\min\{D_{d_0,q}(r),q^{m-r},q^{m/2}\})$ copies.
--
--   Differences from the source:
--   - correction: inner "max{D_{d0,q}(r), q^{m−r}, q^{m/2}}" → min{D_{d0,q}(r), q^{m−r}, q^{m/2}}; reason: typo: the proof sets T_r := min{…} and shows Ω(T_r); with max, r = 0 would demand Ω(q^m) copies, contradicting the O(m^d log q/ε²)-copy tester of [HLM17] quoted on p. 2 (see DISPROOF.md)
--   - correction: hypothesis d0 ≤ ⌊(m(q−1)−2)/2⌋ only → adds 2d0 + 1 ≤ d; reason: the proof uses it ("Since 2d0 + 1 ≤ d, we have C′ ⊆ C") and it is necessary: for d = 0, P_RM = {ω^a|+⟩} is tested with ⌈ln 3/ε⌉ copies (measure each copy in the Fourier basis, accept iff all outcomes are 0), while the printed lemma with d0 = ⌊(m(q−1)−2)/2⌋, r = ⌊m/2⌋ demands Ω(q^{m/2}) copies; excluded cases: d ≤ 2d0
--   - reading: "For all sufficiently large m … Ω(·)" → ∃ c > 0, ∃ m₀, ∀ m ≥ m₀, ∀ q prime, ∀ d, d0, ∀ r ≤ m: c · T_r ≤ k; reason: c and m₀ depend on ε only, as the proof gives (absolute c, threshold from Theorem 3.5 in n = q^m ≥ 2^m); the max over r follows from the bound for every r
--   - encoding: d0 ≤ ⌊(m(q−1)−2)/2⌋ → 2d0 + 2 ≤ m(q−1); reason: equivalent for natural numbers
--   - encoding: "every ε-tester requires at least T copies" → for every k and every M with IsTester (P) ε k M, T ≤ k; reason: Definition 2.1 with the infidelity distance; a tester is the accepting operator 0 ≤ M ≤ I of the two-outcome measurement
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 3.15, p. 16

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Definitions.hex_52.hex_74.Def_TwoFoldOPI_Supplement_rmCount

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Lemma 3.15 (corrected), arXiv:2608.00265v1, p. 16: fix `ε < 1 − π/4`. There are `c > 0` and
`m₀` (depending on `ε` only) such that for all `m ≥ m₀`, every prime `q` and all `d, d₀` with
`d₀ ≤ ⌊(m(q−1)−2)/2⌋` and `2d₀ + 1 ≤ d`, every `ε`-tester for `P_{RM_q[m,d]}` uses at least
`c · max_{0≤r≤m} min{D_{d₀,q}(r), q^{m−r}, q^{m/2}}` copies (printed: inner `max`, no `2d₀+1 ≤ d`). -/
theorem lemma_3_15 (ε : ℝ) (hε : ε < 1 - Real.pi / 4) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (q : ℕ) [Fact q.Prime] (d d₀ : ℕ),
      2 * d₀ + 2 ≤ m * (q - 1) → 2 * d₀ + 1 ≤ d → ∀ r : ℕ, r ≤ m →
      ∀ (k : ℕ) (M : Matrix (Fin k → (Fin m → ZMod q)) (Fin k → (Fin m → ZMod q)) ℂ),
        IsTester (PC (RM q m d)) ε k M →
        c * min (TwoFoldOPI.Supplement.rmCount q r d₀ : ℝ)
          (min ((q : ℝ) ^ (m - r)) ((q : ℝ) ^ ((m : ℝ) / 2))) ≤ k := by sorry

end NoLowDegTest
