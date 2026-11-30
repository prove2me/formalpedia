-- Prove2me | Theorems.hex_45.hex_30.Thm_RecoveryStorage3SUM_PR_fn_one
-- name    : RecoveryStorage3SUM.PR.fn_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:45:52.453546+00:00
-- url     : https://prove2.me/theorems/45302df6-9e3a-411d-9034-7dc8570f2ea5
-- title:
--   One Fiat–Naor structure through the interpreter
-- statement:
--   This lemma is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** Build one Fiat–Naor structure: a dry run of the guest reads its coin-independent parameters, the host draws the guest's coins, the guest preprocessing program of Lemma 2.3 runs through the verified interpreter in a fresh region, and its stored words are copied to the output.
--
--   Composing all phases yields the program whose existence is asserted by the corresponding `Variant` theorem.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §3.1, Algorithm 1, p.7

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RecoveryStorage3SUM.PR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR
open RecoveryStorage3SUM.Variant (lg theta fySteps sampleR labelOf vecS primesIn primeS
  attemptS retry seqOpt blocksS fnOrder gMap fnPr prepSampler Stored WFStored)

/-- **[RAM, FN]** One FN structure: dry guest run, `numCoins` host coins, real guest run in a fresh
region, signed copy of `|ws| :: ws` to the write pointer. -/
theorem fn_one (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (p : ℕ) (Xs : Finset ℤ) (xi : List ℤ) (g wp : ℕ) (A : St X.w) (c : ℕ),
    X.Rp ≤ p → p < 2 * X.Rp → Xs ⊆ X.as.toFinset →
    (∀ i ∈ xi, 0 ≤ i ∧ i < X.n) → valsOf X.as xi = Xs.sort (· ≤ ·) →
    X.S_mk A → VI A vP p → VI A vG g → VI A vWP wp → VI A vXL xi.length → ALo A aXI 0 xi →
    (g + 2) * 2 ^ gx X.cfg X.Gd X.n ≤ 2 ^ (X.w - 3) → EZ A (X.gBase g) →
    wp + 1 + (X.fnWS Xs p c).length < 2 ^ (X.w - 2) →
    Runs X.E ph A c (κ * X.fnOneShape Xs p) (fun A' c' =>
      c' = c + numCoins (X.fnPar Xs p) ∧
      EL A' wp (((X.fnWS Xs p c).length : ℤ) :: X.fnWS Xs p c) ∧
      VI A' vWP (wp + 1 + (X.fnWS Xs p c).length : ℕ) ∧ VI A' vG (g + 2 : ℕ) ∧
      EZ A' (X.gBase (g + 2)) ∧ (∀ m, m < wp → A'.e m = A.e m) ∧ KeepFN A A') := by sorry

end RecoveryStorage3SUM.PR
