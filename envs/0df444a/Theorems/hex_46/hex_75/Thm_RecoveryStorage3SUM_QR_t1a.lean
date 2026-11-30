-- Prove2me | Theorems.hex_46.hex_75.Thm_RecoveryStorage3SUM_QR_t1a
-- name    : RecoveryStorage3SUM.QR.t1a
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:23:33.972851+00:00
-- url     : https://prove2.me/theorems/46751707-925d-51b4-be55-fd94ccc7671a
-- title:
--   Target phase: one Fiat–Naor inversion through the interpreter
-- statement:
--   This lemma is part of the per-target phase (Algorithm 3, lines 5–12) and belongs to the verified word-RAM implementation of the query program (Algorithm 3) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** FN call `u = k L + i'` of target `i` of run `j`: the stored table is run through the interpreter with a copy-on-write image in the fresh region `gb + GK`; the decoded answer goes to `vANS2`.
--
--   The target-phase theorems combine into the phase theorem `RecoveryStorage3SUM.QR.ph_tgt`. Composing all phases then yields the query program asserted by `RecoveryStorage3SUM.Variant.query_ram`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.2–3.3, Algorithms 2–3, pp.8–9

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR

/-- FN call `u = k L + i'` of target `i` of run `j`: the stored table is run through the interpreter
with a copy-on-write image in the fresh region `gb + GK`; the decoded answer goes to `vANS2`. -/
theorem t1a (S : QSt) (hS : S.OK) (hQL : S.G.Qfn.length ≤ S.G.bQ) :
    ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ u < X.KK * X.LL, ∀ Z : ZS,
      DInv X Rl runs dr j i u Z → Z.v vU = u → Z.v vONE3 = 1 →
      ZRuns E X.w ph Z (k₀ * shCall X) (CInv X Rl runs dr j i u) := by sorry

end RecoveryStorage3SUM.QR
