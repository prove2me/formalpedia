-- Prove2me | Theorems.hex_43.hex_f4.Thm_RecoveryStorage3SUM_QR_t2
-- name    : RecoveryStorage3SUM.QR.t2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:57:27.034078+00:00
-- url     : https://prove2.me/theorems/43f455ab-b64b-566f-92f3-ee5475b0bca4
-- title:
--   Target phase: threshold search
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Threshold search: clear the marks, total bucket size, and the threshold `a⋆` with `m⋆` by bisection over `[-Mx-1, Mx]`.
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- Threshold search: clear the marks, total bucket size, and the threshold `a⋆` with `m⋆` by
bisection over `[-Mx-1, Mx]`. -/
theorem t2 (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ Z : ZS,
      DInv X Rl runs dr j i (X.KK * X.LL) Z →
      ZRuns E X.w ph Z (k₀ * shTgt X) (ThInv X Rl runs dr j i) := by sorry

end RecoveryStorage3SUM.QR
