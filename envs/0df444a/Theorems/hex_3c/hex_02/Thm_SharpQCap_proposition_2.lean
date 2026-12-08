-- Prove2me | Theorems.hex_3c.hex_02.Thm_SharpQCap_proposition_2
-- name    : SharpQCap.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:12:15.771464+00:00
-- url     : https://prove2.me/theorems/3c027774-7edf-5bed-bff4-cf073c154a0b
-- title:
--   Proposition 2 — finite-block bound $F_n\le2e^{-at^2/n}+(\sum_{j\le t}\binom nj)^{1/4}\min\{1,d^t/M\}^{1/2}$
-- statement:
--   There are universal constants $a,C_{\mathrm{app}}>0$ such that: for every antidegradable channel $\mathcal N:A'\to B$, with $d=|B|$, every $n$, every integer $t$ with $4C_{\mathrm{app}}\sqrt n\le t\le n/2$, and every generalized $(n,M)$ Bell-target scheme for $\mathcal N$,
--   $$F_n\le2\exp\Big(-\frac{at^2}n\Big)+\Big(\sum_{j=0}^t\binom nj\Big)^{1/4}\min\Big\{1,\frac{d^t}M\Big\}^{1/2}.$$
--   The constants are chosen before the channel, $n$, $t$, $M$ and the scheme.
--
--   Differences from the source:
--   - encoding: integer t → t : ℕ; reason: 4C√n ≤ t forces t ≥ 0
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Proposition 2, p. 4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes

/-!
Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Proposition 2, p. 4:
"There are universal constants `a, C_app > 0` such that the following holds. Let `N : A′ → B` be
antidegradable, put `d := |B|`, and let `t` be an integer with `4C_app√n ≤ t ≤ n/2` (18). Then every
generalized `(n, M)` Bell-target scheme for `N` satisfies
`F_n ≤ 2 exp(−at²/n) + (∑_{j=0}^t C(n, j))^{1/4} min{1, d^t/M}^{1/2}` (19)."
-/

namespace SharpQCap

open WildeQIT

/-- **Proposition 2** (finite-block bound for antidegradable channels). The constants `a` and
`C_app` are universal: chosen before the channel, `n`, `t`, `M` and the scheme. -/
theorem proposition_2 : ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
      (N : QChannel A' B), IsAntidegradable N →
      ∀ n t : ℕ, 4 * C * Real.sqrt n ≤ t → (t : ℝ) ≤ n / 2 →
      ∀ M : ℕ, ∀ S : BellScheme N n M,
        S.fidelity ≤ 2 * Real.exp (-(a * (t : ℝ) ^ 2 / n)) +
          (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ^ ((1 : ℝ) / 4) *
            (min 1 ((Fintype.card B : ℝ) ^ t / M)) ^ ((1 : ℝ) / 2) := by sorry

end SharpQCap
