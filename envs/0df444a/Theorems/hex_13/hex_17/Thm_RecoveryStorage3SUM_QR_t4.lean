-- Prove2me | Theorems.hex_13.hex_17.Thm_RecoveryStorage3SUM_QR_t4
-- name    : RecoveryStorage3SUM.QR.t4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:35.272051+00:00
-- url     : https://prove2.me/theorems/1317ec37-221c-5e0c-96f6-f0dbce1f5145
-- title:
--   Target phase: answer update
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Answer update: `ANS[i] := 0` if `cong(r) - count ≤ 0`.
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- Answer update: `ANS[i] := 0` if `cong(r) - count ≤ 0`. -/
theorem t4 (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ Z : ZS,
      CntInv X Rl runs dr j i Z →
      ZRuns E X.w ph Z k₀ (fun Z' => TInv X Rl runs dr j (i + 1) Z' ∧ BitOK X Rl Z'.e ∧
        Z'.v vI = i ∧ Z'.v vNC = X.cs.length ∧ Z'.v vONE2 = 1) := by sorry

end RecoveryStorage3SUM.QR
