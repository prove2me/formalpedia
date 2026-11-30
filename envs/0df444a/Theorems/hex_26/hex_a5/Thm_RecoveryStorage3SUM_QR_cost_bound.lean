-- Prove2me | Theorems.hex_26.hex_a5.Thm_RecoveryStorage3SUM_QR_cost_bound
-- name    : RecoveryStorage3SUM.QR.cost_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:31.882042+00:00
-- url     : https://prove2.me/theorems/26a5feac-307d-5971-ae05-484186a8f71b
-- title:
--   Query cost is $\tilde O(n^{3/2+\varepsilon})$
-- statement:
--   This lemma is part of the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The total cost of the query phases is at most $C(n+2)^{3/2+\varepsilon}\log^e(n+2)$.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- The total step bound is `Õ(n^{3/2 + a/c})`. -/
theorem cost_bound (S : QSt) (hS : S.OK) (K : QK) : ∃ (e : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : QCtx, X.S = S →
      qrCost X K + 1 ≤ softSteps C (3 / 2 + (S.cfg.a : ℝ) / S.cfg.c) e X.n := by sorry

end RecoveryStorage3SUM.QR
