-- Prove2me | Theorems.hex_3c.hex_fe.Thm_RecoveryStorage3SUM_QR_tcount
-- name    : RecoveryStorage3SUM.QR.tcount
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:26.92524+00:00
-- url     : https://prove2.me/theorems/3cfe3b95-0d7e-5643-a6ab-ff8ac90bc4a0
-- title:
--   The capped walk count equals the subtracted count of $z_j(c)$
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The walk count over the capped buckets equals the subtracted count of `z_j(c)`.
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- The walk count over the capped buckets equals the subtracted count of `z_j(c)`. -/
theorem tcount (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ)
    (c : ℤ) : walkSum X Rl runs dr j c = cntT X Rl runs dr j c := by sorry

end RecoveryStorage3SUM.QR
