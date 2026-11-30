-- Prove2me | Theorems.hex_1e.hex_3d.Thm_RecoveryStorage3SUM_PR_fn_eval
-- name    : RecoveryStorage3SUM.PR.fn_eval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:22:57.915005+00:00
-- url     : https://prove2.me/theorems/1e3dad6a-27eb-4459-a245-72192b48e8eb
-- title:
--   The guest evaluation block computes the padded map
-- statement:
--   This lemma supports the Fiat–Naor build step `fn_one` (Algorithm 1, line 8) and belongs to the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** The guest eval block `gEval`: `EOUT := evalV (2p) (fnF Xs p) [EIN] mod 2^wg`, computed from the marked table, `AS`, `BSO` and the part indices `aXI`; it writes only `EOUT` and variables `≥ 56`, and no array or external cell.
--
--   It is used in the proof of `RecoveryStorage3SUM.PR.fn_one`, which builds one Fiat–Naor structure inside the host preprocessing program.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR
import Definitions.hex_0d.hex_6d.Def_RecoveryStorage3SUM_I1U3

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR

/-- **[RAM, FN]** The guest eval block `gEval`: `EOUT := evalV (2p) (fnF Xs p) [EIN] mod 2^wg`,
computed from the marked table, `AS`, `BSO` and the part indices `aXI`; it writes only `EOUT` and
variables `≥ 56`, and no array or external cell. -/
theorem fn_eval : ∃ ev : HS, ev.EvalFree ∧ ev.CoinFree ∧ ∃ κe : ℕ,
    ∀ X : PCtx, X.Good → X.cfg.n0 < X.n → ∀ (p : ℕ) (Xs : Finset ℤ) (xi : List ℤ) (wg : ℕ)
      (Z : ZS) (x : ℤ), 1 ≤ p → (∀ i ∈ xi, 0 ≤ i ∧ i < X.n) → xi.length ≤ X.n →
      valsOf X.as xi = Xs.sort (· ≤ ·) →
      Z.v vP = p → Z.v vN = X.n → Z.v vXL = xi.length →
      (∀ i < xi.length, Z.a aXI i = xi.getD i 0) → (∀ i < X.n, Z.a aAS i = X.as.getD i 0) →
      (∀ i < X.n, Z.a aBSO i = X.bso.getD i 0) →
      (∀ ia ib, ia < X.n → ib < X.n → Z.a aMK (ia * X.n + ib) =
        if X.as.getD ia 0 + X.bso.getD ib 0 ∈ markedSet X.Rl.toFinset X.bs.toFinset then 1
        else 0) →
      2 * p < 2 ^ wg → wg + 2 ≤ X.w → InGr wg x → Z.v EIN = x →
      ZRuns X.E X.w ev Z κe (fun Z' =>
        Z'.v EOUT = ((evalV (2 * p) (X.fnF Xs p) x % 2 ^ wg : ℕ) : ℤ) ∧
        (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by sorry

end RecoveryStorage3SUM.PR
