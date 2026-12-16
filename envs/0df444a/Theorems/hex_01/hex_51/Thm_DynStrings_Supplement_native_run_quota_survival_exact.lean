-- Prove2me | Theorems.hex_01.hex_51.Thm_DynStrings_Supplement_native_run_quota_survival_exact
-- name    : DynStrings.Supplement.native_run_quota_survival_exact
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-16T01:11:33.687821+00:00
-- url     : https://prove2.me/theorems/0151d71c-99fd-5611-8d75-b627f7318e12
-- title:
--   Exact survival probability for a quota-bounded Word-RAM command
-- statement:
--   Consider a randomized Word-RAM command with a finite quota and an invariant on its configurations. On a terminal configuration with quota $q$, suppose acceptance has probability $p^q$. At a live configuration, assume $q>0$ and the next step survives with probability $p$. Assume a surviving step leads to an invariant configuration at quota $q-1$ after staging that preserves the coin cursor. On every tape, suppose command acceptance at the current configuration is equivalent to survival of that step and acceptance of the resumed command. Then the full command accepts with probability $p^q$.
-- source:
--   Supporting lemma for the exact Word-RAM obligation of Optimal Dynamic Strings in Compressed Space, Theorem 6.1. It applies the exact conditional execution law on Prove2Me (cbcea511-e181-59ac-93de-6da2505267b9).

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open DynStrings.Supplement MeasureTheory
open scoped ENNReal

theorem DynStrings.Supplement.native_run_quota_survival_exact {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (stepCode command : Program) (stepTime : ℕ) (commandTime : ℕ → ℕ)
    (invariant terminal : ℕ → Config w → Prop) (survives accepted : Config w → Prop)
    (stepInput resume : Config w → Config w) (cursor : ∀ c, (resume c).mem.coin = c.mem.coin)
    (p : ENNReal) (bounded : p ≤ 1)
    (terminalMass : ∀ q c, invariant q c → terminal q c →
      coinLaw {ω | accepted (run junk command ω c (commandTime q))} = p ^ q)
    (positive : ∀ q c, invariant q c → ¬terminal q c → 0 < q)
    (liveMass : ∀ q c, invariant q c → ¬terminal q c →
      coinLaw {ω | survives (run junk stepCode ω (stepInput c) stepTime)} = p)
    (advance : ∀ q c, invariant q c → ¬terminal q c →
      ∀ ω, survives (run junk stepCode ω (stepInput c) stepTime) →
        invariant (q - 1) (resume (run junk stepCode ω (stepInput c) stepTime)))
    (decompose : ∀ q c, invariant q c → ¬terminal q c →
      ∀ ω, accepted (run junk command ω c (commandTime q)) ↔
        survives (run junk stepCode ω (stepInput c) stepTime) ∧
          accepted (run junk command ω (resume (run junk stepCode ω (stepInput c) stepTime)) (commandTime (q - 1))))
    (quota : ℕ) (start : Config w) (ready : invariant quota start) :
    coinLaw {ω | accepted (run junk command ω start (commandTime quota))} = p ^ quota := by sorry
