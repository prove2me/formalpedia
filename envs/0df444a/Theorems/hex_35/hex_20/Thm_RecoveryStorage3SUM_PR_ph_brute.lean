-- Prove2me | Theorems.hex_35.hex_20.Thm_RecoveryStorage3SUM_PR_ph_brute
-- name    : RecoveryStorage3SUM.PR.ph_brute
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:45:18.134057+00:00
-- url     : https://prove2.me/theorems/3520834a-0f07-57e6-aa1e-627323f71381
-- title:
--   Preprocessing phase: brute-force mode
-- statement:
--   This phase is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** For $n\le n_0$, store the input words $[0,n]\mathbin{+\!\!+}A\mathbin{+\!\!+}B$.
--
--   **Form.** For the static data of the construction there is host code in the verified structured language, depending only on that static data, such that from every memory state satisfying the invariant of the preceding phases it runs to a state satisfying the invariant of this phase, within a constant times the phase's cost shape. The code is coin-free unless the phase draws the coins of the sampler, in which case its coin draws are exactly the sampler's.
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

/-- P1: brute output `[0,n] ++ as ++ bs`. -/
theorem ph_brute (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.n ≤ X.cfg.n0 → (([0, (X.n : ℤ)] ++ X.as ++ X.bs).length + 2) * X.w < 2 ^ (X.w - 2) →
    ∀ (A : St X.w) c, X.S_in A → X.ExtInit A →
    Runs X.E ph A c (κ * X.sh0)
      (fun A' c' => OutOK A' ([0, (X.n : ℤ)] ++ X.as ++ X.bs) ∧ c' = c) := by sorry

end RecoveryStorage3SUM.PR
