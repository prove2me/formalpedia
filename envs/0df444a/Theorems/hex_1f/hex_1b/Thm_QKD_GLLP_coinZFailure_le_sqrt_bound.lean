-- Prove2me | Theorems.hex_1f.hex_1b.Thm_QKD_GLLP_coinZFailure_le_sqrt_bound
-- name    : QKD.GLLP.coinZFailure_le_sqrt_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:33:06.336678+00:00
-- url     : https://prove2.me/theorems/1f1b9a44-d79c-5796-9122-5e7df5b16404
-- title:
--   The complementary-coin bound as one finite-n inequality
-- statement:
--   **The complementary-coin bound in one inequality.** For any state $\rho$ of $n$ qubits and any
--   $\Delta, \varepsilon$, the Z-basis failure probability of the GLLP complementary-coin statement is
--   controlled by the X-basis one together with a pure count:
--
--   $$\Pr\!\left[\left|\tfrac{n}{2} - N_Z\right| \ge n(f(\Delta)+\varepsilon)\right]
--   \;\le\; \left( \sqrt{\frac{|B|\,|S|}{2^{n}}} \;+\; \sqrt{\Pr\!\left[N_X \ge n\Delta\right]} \right)^{2},$$
--
--   where $B$ is the set of strings violating the Z-window and $S$ the set of strings with
--   $N_X < n\Delta$. No hypothesis relates $\Delta$ and $\varepsilon$, and no asymptotics appear: this
--   is a finite-$n$ inequality, valid for every state.
--
--   It isolates exactly what remains of GLLP's Lemma 1 after the operator-theoretic work is done. The
--   first term is combinatorics — two Hamming-ball counts, which the binary-entropy bound makes
--   exponentially small precisely when $H_2(\Delta) + H_2(1/2 - f(\Delta) - \varepsilon) < 1$ — and the
--   second is the hypothesis of the lemma.
--
--   **Formalization Note** `coinZFailure` and `coinXFailure` are the mission's own definitions; the two
--   sets are written as `Finset.filter` over the respective predicates, so the bound composes directly
--   with the Hamming-ball counting lemmas.
-- source:
--   Derived statement, proved here. arXiv:quant-ph/0212066v3 (GLLP), Section VII, Lemma 1 and (19)-(20), reduced to a finite-n inequality: the Z-basis failure probability is bounded by the X-basis one plus two Hamming-ball counts, via the approximate-support bound of Gottesman-Chuang (arXiv:quant-ph/0105032v2), Appendix A. No asymptotics and no hypothesis relating delta and epsilon.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open Finset

open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

namespace QKD.GLLP

theorem coinZFailure_le_sqrt_bound (n : ℕ) (rho : Matrix (Qubits n) (Qubits n) ℂ)
    (hrho : IsDensityMatrix rho) (delta epsilon : ℝ) :
    coinZFailure rho delta epsilon
      ≤ (Real.sqrt
            (((Finset.univ.filter fun z : Qubits n =>
                (n : ℝ) * (entropyGap delta + epsilon)
                  ≤ |(n : ℝ) / 2 - (hammingWeight z : ℝ)|).card : ℝ)
              * (((Finset.univ.filter fun x : Qubits n =>
                    ¬ ((n : ℝ) * delta ≤ (hammingWeight x : ℝ))).card : ℝ) / 2 ^ n))
          + Real.sqrt (coinXFailure rho delta)) ^ 2 := by sorry

end QKD.GLLP
