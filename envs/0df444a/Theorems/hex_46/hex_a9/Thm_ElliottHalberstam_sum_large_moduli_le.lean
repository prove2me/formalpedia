-- Prove2me | Theorems.hex_46.hex_a9.Thm_ElliottHalberstam_sum_large_moduli_le
-- name    : ElliottHalberstam.sum_large_moduli_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:44:45.024943+00:00
-- url     : https://prove2.me/theorems/46a950b3-ff90-5b4a-bacc-8e51e1fcd29d
-- title:
--   The large moduli in Bombieri–Vinogradov
-- statement:
--   For $Q_1, U, V \ge 1$ and $Q, N \in \mathbb{N}$,
--   $$\sum_{Q_1<d\le Q}\frac{P_N(d)}{\varphi(d)} \le \big(\lfloor\log_2 Q\rfloor + 1\big)\,\mathrm{moduliBlockBound}(Q, Q_1, U, V, N),$$
--   where $P_N(d) = \mathop{{\sum}^{*}}\limits_{\chi \bmod d} \big|\sum_{n \le N}\Lambda(n)\chi(n)\big|$ (`primSum`), the sum over primitive characters modulo $d$ and $\mathrm{moduliBlockBound}(D, Q_1, U, V, N) = 4D\,\psi(V) + 8D^2 U(\log N + \psi(V)) + (\lfloor\log_2 N\rfloor + 1)(2 + \log(N+1))\log N\,\big(14N/Q_1 + 18N/\sqrt V + 16N/\sqrt U + 20D\sqrt N\big)$, with $\psi(V) = \sum_{e \le V}\Lambda(e)$.
--
--   _Role:_ the large-sieve part of the proof: moduli above $Q_1$ are handled without Siegel–Walfisz.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeModuli.lean#L84-L118

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli

open Finset ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.sum_large_moduli_le {Q₁ U V : ℕ} (hQ₁ : 1 ≤ Q₁) (hU : 1 ≤ U) (hV : 1 ≤ V) (Q N : ℕ) :
    ∑ d ∈ Ioc Q₁ Q, ((d.totient : ℝ))⁻¹ * primSum N d ≤
      (Nat.log 2 Q + 1 : ℕ) * moduliBlockBound Q Q₁ U V N := by sorry
