-- Prove2me | Theorems.hex_1b.hex_18.Thm_MetricMSO_assignmentFamily_count_bits
-- name    : MetricMSO.assignmentFamily_count_bits
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:06:25.391644+00:00
-- url     : https://prove2.me/theorems/1b184a1f-9fca-4087-bc95-99afe80f79da
-- title:
--   Quadratic bit bound for counting families of free-set assignments
-- statement:
--   For any well-scoped formula whose displayed free variables all occur, let $N$ be the length of any of the six task inputs. For every family of assignments to the displayed vertex and edge sets, its cardinality has a self-delimiting binary code of length at most $2N^2+3$. This applies to all satisfying assignments and to any optimal subfamily, including the empty family.
-- source:
--   Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Definition 2.7 and Theorem 2.8, pp. 16-17. Auxiliary bit-complexity lemma.

import Mathlib
import Definitions.hex_37.hex_db.Def_MetricMSO_encodeInput
import Definitions.hex_58.hex_2e.Def_MetricMSO_IsFormulaIn

namespace MetricMSO

theorem assignmentFamily_count_bits {I : Instance} {φ : Formula} {rV rE : ℕ}
    (h : IsFormulaIn φ rV rE) (task : Task) (w : Weights I rV rE)
    (S : Set (Assignment I rV rE)) :
    (ExponomialAssortment.FPTAS.encodeNat S.ncard).length ≤
      2 * (encodeInput task I φ rV rE w).length ^ 2 + 3 := by sorry

end MetricMSO
