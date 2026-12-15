-- Prove2me | Theorems.hex_47.hex_8e.Thm_GottesmanChuang_weight_concentration
-- name    : GottesmanChuang.weight_concentration
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:09:33.506737+00:00
-- url     : https://prove2.me/theorems/478e1768-05e5-58d8-b1b7-774b0be1b3f5
-- title:
--   Gottesman-Chuang Appendix A, Lemma 1: the out-of-range probability bound
-- statement:
--   **Gottesman–Chuang, Appendix A, Lemma 1 (the out-of-range probability bound).** Let $\sigma$ be a
--   state of $n$ qubits supported on computational-basis strings of weight at most $r$, with
--   $2r \le n$, and let $m \le n/2$. Measuring $H^{\otimes n}\sigma H^{\otimes n}$ in the computational
--   basis gives a weight outside the window $(m,\, n-m)$ with probability at most
--
--   $$2\,\frac{e^{\,n H(m/n)}\; e^{\,n H(r/n)}}{2^{n}},$$
--
--   where $H$ is the binary entropy. This is the paper's estimate
--   $2^{1+[H(1/2-\Delta)+H(c)-1]M}$ with its asymptotic approximations discharged: the bound holds for
--   every $n$, with the stated constants and no hidden "$\approx$".
--
--   The bound is exponentially small exactly when $H(m/n) + H(r/n) < 1$, the paper's condition (2).
--   Since $H(m/n) < 1$ whenever $m < n/2$ and $H(r/n) \to 0$ as $r/n \to 0$, a state spread over few
--   low-weight strings has its complementary-basis weight concentrated near $n/2$.
--
--   **Formalization Note** `densityEvent` sums the outcome probabilities over an event; the event here
--   is the union of the two Hamming tails, `|z| ≤ m ∨ n - m ≤ |z|`. The two exponential factors come
--   from counting the Hamming ball of radius $m$ (twice, once per tail) and the support of $\sigma$;
--   both use the entropy bound on binomial sums.
-- source:
--   arXiv:quant-ph/0105032v2 (Gottesman and Chuang, 'Quantum Digital Signatures'), Appendix A, Lemma 1 and eq. (1)-(2), with the paper's asymptotic estimates discharged. Cited by arXiv:quant-ph/0212066v3 (GLLP), Section VII, for the probability-one pure-state case of its Lemma 1. Stated for the literal Hadamard rotation and for mixed states; see the submission explanation for both differences from the source.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

namespace GottesmanChuang

theorem weight_concentration (n r m : ℕ) (σ : Matrix (Qubits n) (Qubits n) ℂ)
    (hσ : IsDensityMatrix σ) (hsupp : ∀ x : Qubits n, r < hammingWeight x → (σ x x).re = 0)
    (hr : 2 * r ≤ n) (hm : 2 * m ≤ n) (hmn : m ≤ n) :
    densityEvent (hadamardN n * σ * (hadamardN n)ᴴ)
        (fun z => hammingWeight z ≤ m ∨ n - m ≤ hammingWeight z)
      ≤ 2 * Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ)))
          * Real.exp ((n : ℝ) * Real.binEntropy ((r : ℝ) / (n : ℝ))) / 2 ^ n := by sorry

end GottesmanChuang
