-- Prove2me | Theorems.hex_39.hex_46.Thm_RecoveryStorage3SUM_Variant_asymp
-- name    : RecoveryStorage3SUM.Variant.asymp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:29:40.907057+00:00
-- url     : https://prove2.me/theorems/3946cd3c-ce21-488c-8289-cd7e3e9cdd44
-- title:
--   Parameter facts and the final error sum
-- statement:
--   For $\varepsilon=a/c\in[0,1/2]$, polynomial bounds $H,\kappa$, $d>0$, and the constants $C_3$ of Lemma 4.3 and $C_{11}$ of Corollary 4.11, there are repetition constants $c_K,c_J,c_A$, an exponent $D\ge1$ and $n_1$ such that for all $n\ge n_1$ the integer parameters satisfy: $1\le\tau$, $4\tau\le L$, $2\le R_p\le(n+2)^5$, $s\le n$, $n\lceil n/L\rceil\le 2R_p$; the expected squared load bound of Lemma 4.3 is at most $2n^2$; $2K\cdot2n^2\le\theta$; and
--
--   $$n^2e^{-\tau s/n}+J2^{-N_A}+(2H(n+2)^\kappa+1)\,(2q)^J+JKL\,(2R_p+2)^{-(D-1)}\le(n+2)^{-d},$$
--
--   where $q$ is the per-run failure bound of Corollary 4.11.
--
--   This is the parameter computation of §5.1–5.2 for the integer parameters.
-- source:
--   Carmel, Kosoburd, Krauthgamer, Recovery Beats Storage: Improved Space for Preprocessed 3SUM, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf, §5.1–5.2, pp.13–14

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec

set_option autoImplicit false

namespace RecoveryStorage3SUM.Variant

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler in
/-- **[pure, real analysis]** The parameter facts behind the instantiation of the parametric §4
layer, and the final error sum, for `n ≥ n1`. `C3`, `C11` are the constants of `Param.lemma_4_3`
and `Param.corollary_4_11`; the last summand is `JKLη` with `η = (2Rp+2)^{-(D-1)}`. -/
theorem asymp (a c : ℕ) (hc : 0 < c) (hac : 2 * a ≤ c) (H κ : ℕ) (d : ℝ) (hd : 0 < d)
    (C3 C11 : ℝ) (hC3 : 0 < C3) (hC11 : 0 < C11) :
    ∃ (cK cJ cA D n1 : ℕ), 1 ≤ D ∧ ∀ cfg : Cfg, cfg.a = a → cfg.c = c → cfg.cK = cK →
      cfg.cJ = cJ → cfg.cA = cA → cfg.D = D → ∀ n : ℕ, n1 ≤ n →
      1 ≤ n ∧ 1 ≤ cfg.tau n ∧ 1 ≤ cfg.L n ∧ 4 * cfg.tau n ≤ cfg.L n ∧ 2 ≤ cfg.Rp n ∧
      (cfg.Rp n : ℝ) ≤ ((n : ℝ) + 2) ^ 5 ∧ cfg.s n ≤ n ∧ 0 < theta n ∧
      n * ((n + cfg.L n - 1) / cfg.L n) ≤ 2 * cfg.Rp n ∧
      (n : ℝ) ^ 2 + (cfg.tau n : ℝ) * (n : ℝ) ^ 2 / (cfg.L n : ℝ) +
          C3 * (n : ℝ) ^ 3 * Real.log ((n : ℝ) + 2) / (cfg.Rp n : ℝ) +
          C3 * (n : ℝ) ^ 4 * Real.log ((n : ℝ) + 2) / ((cfg.L n : ℝ) * (cfg.Rp n : ℝ)) ≤
        2 * (n : ℝ) ^ 2 ∧
      2 * (cfg.K n : ℝ) * (2 * (n : ℝ) ^ 2) ≤ (theta n : ℝ) ∧
      (n : ℝ) ^ 2 * Real.exp (-((cfg.tau n : ℝ) * (cfg.s n : ℝ) / (n : ℝ))) +
          (cfg.J n : ℝ) * (1 / 2 : ℝ) ^ cfg.NA n +
          (2 * H * ((n : ℝ) + 2) ^ κ + 1) *
            (2 * (C11 * (cfg.s n : ℝ) * (n : ℝ) * Real.log ((n : ℝ) + 2) / (cfg.Rp n : ℝ) +
              C11 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((cfg.Rp n : ℝ) * (cfg.tau n : ℝ)) +
              2 * (cfg.tau n : ℝ) * ((2 * cfg.tau n : ℝ) / (cfg.L n : ℝ)) ^ cfg.K n)) ^ cfg.J n +
          (cfg.J n : ℝ) * (cfg.K n : ℝ) * (cfg.L n : ℝ) *
            (2 * (cfg.Rp n : ℝ) + 2) ^ (-((D : ℝ) - 1)) ≤
        ((n : ℝ) + 2) ^ (-d) := by sorry

end RecoveryStorage3SUM.Variant
