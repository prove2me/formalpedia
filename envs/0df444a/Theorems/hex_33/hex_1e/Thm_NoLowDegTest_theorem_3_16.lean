-- Prove2me | Theorems.hex_33.hex_1e.Thm_NoLowDegTest_theorem_3_16
-- name    : NoLowDegTest.theorem_3_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:53:05.949994+00:00
-- url     : https://prove2.me/theorems/331ed889-2d56-5428-9f60-0a80fb3e2b8d
-- title:
--   Theorem 3.16 — no low-degree test: every $\varepsilon$-tester for degree-$d$ phase states needs $\Omega(\binom{\lfloor m/2\rfloor}{\le\lfloor(d-1)/2\rfloor})$ copies
-- statement:
--   Fix $\varepsilon<1-\pi/4$ and set $d_0=\lfloor(d-1)/2\rfloor$. There are $c>0$ and $m_0$, depending only on $\varepsilon$, such that for all $m\ge m_0$, every prime $q$ and every $d\ge1$, every $\varepsilon$-tester (infidelity distance) for the set $P_{\mathrm{RM}_q[m,d]}$ of $m$-variate degree-$d$ phase states over $\mathbb F_q$ that uses $k$ copies has
--   $$k\ge c\binom{\lfloor m/2\rfloor}{\le d_0}=c\sum_{j=0}^{d_0}\binom{\lfloor m/2\rfloor}{j}.$$
--
--   Differences from the source:
--   - reading: "For all sufficiently large m, every ε-tester … requires Ω(·) copies" → ∃ c > 0, ∃ m₀, ∀ m ≥ m₀, ∀ q prime, ∀ d ≥ 1: c · Σ_{j ≤ d0} binom(⌊m/2⌋, j) ≤ k; reason: c and m₀ depend on ε only, uniformly in q and d; the paper says the bounds hold for fixed or growing q and rule out poly(m, d, q) testers (p. 4), and the proof gives this uniformity
--   - encoding: d unrestricted → d ≥ 1; reason: at d = 0, d0 = ⌊−1/2⌋ = −1 and binom(⌊m/2⌋, ≤ −1) = 0, so the printed bound is vacuous
--   - encoding: degree-d phase states |ψ_f⟩, deg f ≤ d → P_{RM_q[m,d]} = {|ψ_c⟩ : c ∈ RM_q[m,d]}; reason: the same set of states (Definition 1.2 with C = RM_q[m,d])
--   - encoding: "every ε-tester requires at least T copies" → for every k and every M with IsTester (P) ε k M, T ≤ k; reason: Definition 2.1 with the infidelity distance; a tester is the accepting operator 0 ≤ M ≤ I of the two-outcome measurement
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Theorem 3.16, p. 17

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

/-- Theorem 3.16, arXiv:2608.00265v1, p. 17: fix `ε < 1 − π/4` and set `d₀ = ⌊(d−1)/2⌋`. For all
sufficiently large `m`, every `ε`-tester for `P_{RM_q[m,d]}` requires `Ω(binom(⌊m/2⌋, ≤ d₀))` copies,
where `binom(r, ≤ d₀) = ∑_{j ≤ d₀} binom(r, j)`; the constant and the threshold depend on `ε` only
(uniform in the prime `q` and in `d ≥ 1`). -/
theorem theorem_3_16 (ε : ℝ) (hε : ε < 1 - Real.pi / 4) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (q : ℕ) [Fact q.Prime] (d : ℕ), 1 ≤ d →
      ∀ (k : ℕ) (M : Matrix (Fin k → (Fin m → ZMod q)) (Fin k → (Fin m → ZMod q)) ℂ),
        IsTester (PC (RM q m d)) ε k M →
        c * (∑ j ∈ Finset.range ((d - 1) / 2 + 1), ((m / 2).choose j : ℝ)) ≤ k := by sorry

end NoLowDegTest
