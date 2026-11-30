-- Prove2me | Theorems.hex_45.hex_2b.Thm_RecoveryStorage3SUM_PR_ph_fn
-- name    : RecoveryStorage3SUM.PR.ph_fn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:45:23.942051+00:00
-- url     : https://prove2.me/theorems/452b6736-d3a6-560f-9f6f-212255df4ed8
-- title:
--   Preprocessing phase: the Fiat–Naor structures
-- statement:
--   This phase is part of the verified word-RAM implementation of the preprocessing program (Algorithm 1) of the rational-$\varepsilon$ data structure for preprocessed 3SUM.
--
--   **Content.** For every run $j$: store the prime and the $KL$ sorted parts, and build the $KL$ Fiat–Naor structures of the padded maps $G^{(k)}_i$ (line 8 of Algorithm 1), drawing their coins as the specification's coin blocks.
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

/-- P9: per run `j`: prime, parts, and the `KL` FN tables (guest `fn_prep` through the
interpreter, coins `c2 .. c3` drawn by the host as `blocksS`). -/
theorem ph_fn (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ runsL, X.att.1 = some runsL → ∀ (A : St X.w),
    X.S_att A → EL A 1 X.headW → VI A vWP (1 + X.headW.length : ℕ) → EZ A (2 ^ (X.w - 2)) →
    ((X.headW ++ X.runsW runsL).length + 2) * X.w < 2 ^ (X.w - 2) →
    Runs X.E ph A X.c2 (κ * X.shFN runsL) (fun A' c' => VI A' vWH X.w ∧
      EL A' 1 (X.headW ++ X.runsW runsL) ∧
      VI A' vWP (1 + (X.headW ++ X.runsW runsL).length : ℕ) ∧ c' = (X.blk runsL).2) := by sorry

end RecoveryStorage3SUM.PR
