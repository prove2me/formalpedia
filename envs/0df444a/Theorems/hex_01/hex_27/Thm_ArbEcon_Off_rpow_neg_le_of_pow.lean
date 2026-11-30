-- Prove2me | Theorems.hex_01.hex_27.Thm_ArbEcon_Off_rpow_neg_le_of_pow
-- name    : ArbEcon.Off.rpow_neg_le_of_pow
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T07:48:09.532417+00:00
-- url     : https://prove2.me/theorems/012703c3-1332-4148-8141-267964e136ea
-- title:
--   A power certificate for a negative real exponent
-- statement:
--   Let $N\ge1$, $q\ge1$, $R_d>0$, and $a,b,R_n$ be natural numbers. If
--   $$R_d^qN^b\le R_n^qN^a,$$
--   then
--   $$N^{-(a-b)/q}\le R_n/R_d.$$
--   The exponents and quotient on the right of the conclusion are interpreted in
--   the real numbers.
-- source:
--   https://github.com/DrMurphyIsIn/Arda/blob/af4fde8972eb6d4e78c7d9a95933b18b81adf52d/telperion/examples/zeta_reflection/lean/EMZetaOfflineCheck.lean#L182-L201

import Definitions.hex_6e.hex_a7.Def_ArdaRH65K_Probes_ArbEconomics_Sound
import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Definitions.hex_bf.hex_7f.Def_ArdaRH65K_Turing121_EMZetaHigh
import Definitions.hex_a7.hex_2c.Def_ArdaRH65K_Turing121_EMZetaHighCheck
import Definitions.hex_30.hex_c6.Def_ArdaRH65K_Turing121_EMZetaOfflineCheck
import Definitions.hex_48.hex_41.Def_ArdaRH65K_Turing121_EMZetaOfflineCore
import Definitions.hex_3e.hex_28.Def_ArdaRH65K_Turing121_EMZetaOfflineEval
import Definitions.hex_7a.hex_58.Def_ArdaRH65K_Turing121_EMZetaOfflineSound
import Definitions.hex_b8.hex_ef.Def_ArdaRH65K_Turing121_EMZetaTail
import Definitions.hex_bf.hex_16.Def_ArdaRH65K_Turing121_Probes_ArbEconomics_Zeta
import Definitions.hex_fc.hex_6c.Def_ArdaRS_Arithmetic
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.IntervalCases
namespace ArbEcon
end ArbEcon
namespace ArbEcon.OrderK
end ArbEcon.OrderK
namespace ZetaReflection
end ZetaReflection
namespace ZetaReflection.EMHigh
end ZetaReflection.EMHigh
/-  EMZetaOfflineCheck.lean -- lane offline: the KERNEL-ONLY assembly of an order-(2K+1)
    Euler-Maclaurin enclosure of ζ(σ + i t) at a rational `σ = (a - b)/q` (any sign, `σ > -2K`) and a
    dyadic `t = tn / 2^tq > 0`.

      * `gpochG`, `pochRI_eq_gpochG`  -- the Gaussian-integer rising factorial
                                         `(q u)^k (σ + i t)_k` (`u = 2^tq`);
      * `corrDataG`, `corr_eqG`       -- the exact correction factor `emCorr K (σ + i t) N` as
                                         `(BreN + i BimN) / BD` in integers;
      * `pnG`, `pochNormSq_eq_pnG`    -- the remainder numerator `Π_{j<k} ((sN + j q)² u² + tn² q²)`;
      * `rpow_neg_le_of_pow`          -- `N^(-σ) ≤ Rn/Rd` from `Rd^q N^b ≤ Rn^q N^a`;
      * `remOddG`, `remOddG_sound`    -- the odd-saw remainder of `EMOff.em_zeta_orderK_enclosure_odd_ext`
                                         (valid off the line, `σ > -2K`) as `EN/ED`;
      * `zeta_ballG`                  -- the evaluator balls after `N-1` and `N` terms plus any remainder
                                         bound give balls for `Re ζ(s)`, `Im ζ(s)`;
      * `checkG`, `checkG_sound`      -- ONE Boolean checker (run by `decide +kernel`) and its
                                         soundness: `lo/D ≤ Re ζ(σ + i t) ≤ hi/D`, same for `Im`.

    conjecture1_proved = False.  Finite interval arithmetic at one point; nothing about RH.
-/




open Complex ZetaReflection ZetaReflection.EMHigh
open scoped Nat Real

section
namespace ArbEcon
end ArbEcon
open ArbEcon

section
namespace ArbEcon.Off
end ArbEcon.Off
open ArbEcon.Off

open ArbEcon.OrderK (betaN Lbeta  )

/-! ## A. The Gaussian-integer rising factorial at `σ = sN/q`, `t = tn/u`. -/















/-! ## B. The remainder numerator and `N^(-σ)`. -/

theorem ArbEcon.Off.rpow_neg_le_of_pow (N : ℕ) (hN : 1 ≤ N) (a b q : ℕ) (hq : 1 ≤ q) (Rn Rd : ℕ)
    (hRd : 0 < Rd) (h : Rd ^ q * N ^ b ≤ Rn ^ q * N ^ a) :
    (N : ℝ) ^ (-(((a : ℝ) - b) / q)) ≤ (Rn : ℝ) / Rd := by sorry
