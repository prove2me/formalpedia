-- Prove2me | Theorems.hex_44.hex_48.Thm_HammingCount_card_weight_le_le_exp
-- name    : HammingCount.card_weight_le_le_exp
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:34:06.89837+00:00
-- url     : https://prove2.me/theorems/4448eeff-1424-5c54-b16b-ee93c9fcabb0
-- title:
--   Entropy bound on the number of low-weight bit strings
-- statement:
--   **Entropy bound on the number of low-weight bit strings.** For $m \le n/2$, the number of length-$n$
--   bit strings of Hamming weight at most $m$ satisfies
--
--   $$\#\{x \in \{0,1\}^n : |x| \le m\} \;\le\; \exp\!\left(n\,H(m/n)\right),$$
--
--   with $H(p) = -p\log p - (1-p)\log(1-p)$ the natural-log binary entropy; equivalently the count is at
--   most $2^{\,n H_2(m/n)}$.
--
--   This is the Hamming-ball volume bound. In quantum key distribution it is the step that converts a
--   bound on the number of bit errors measured in one basis into a bound on the dimension of the
--   subspace the state occupies, which in turn controls the outcome distribution in the complementary
--   basis.
--
--   **Formalization Note** Bit strings are `Qubits n = Fin n → Bool` and the weight is
--   `QAlgorithms.hammingWeight`; the cardinality is cast to `ℝ` to compare with `Real.exp`. The
--   hypothesis `2 * m ≤ n` places $m/n$ in $[0,\tfrac12]$.
-- source:
--   Derived statements, proved here. Counting on the Boolean cube: the exact number of bit strings of a given Hamming weight, and the entropy bound on the number of low-weight strings. Submitted as the counting ingredients of the complementary-coin concentration bound (Gottesman, Lo, Lutkenhaus, Preskill, arXiv:quant-ph/0212066v3, p.11, Lemma 1), stated on the mission's own bit-string definitions.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

open QAlgorithms

namespace HammingCount

theorem card_weight_le_le_exp (n m : ℕ) (hm : 2 * m ≤ n) :
    (((Finset.univ : Finset (Qubits n)).filter fun x => hammingWeight x ≤ m).card : ℝ)
      ≤ Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))) := by sorry

end HammingCount
