-- Prove2me | Theorems.hex_1e.hex_2e.Thm_Scotts_Cohen_ProductScottReduction_isSatisfiable_scottCH_of_arithmetic_obstruction
-- name    : Scotts.Cohen.ProductScottReduction.isSatisfiable_scottCH_of_arithmetic_obstruction
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-30T05:02:21.145431+00:00
-- url     : https://prove2.me/theorems/1e2e33dd-5dcd-52f5-8cfe-52e20ce5dbe9
-- title:
--   Reduction of consistent_with_ch to the hereditary arithmetic obstruction
-- statement:
--   Let $I$ be an uncountable index set of cardinality $|I| \le \mathfrak{c}$ (the continuum), and let $\mathbb{B}_I$ denote the Collapse-Cohen product complete Boolean algebra indexed by $I$. Suppose the hereditary arithmetic obstruction holds in $V^{\mathbb{B}_I}$: no positive condition $\Gamma \in \mathbb{B}_I$ forces a globally hereditary five-field arithmetic presentation code $D$ to be valid, countably saturated, and admit an elementary embedding $f$ from the canonical natural-number structure $(\omega, 0, 1, +, \times)$. Then
--
--   $$\big(\mathrm{ZFC} \cup \{\sigma_{\mathrm{CH}}\}\big)\ \text{is satisfiable.}$$
--
--   This theorem discharges CH, existence, and uniqueness up to isomorphism in the Collapse-Cohen forcing extension and reduces the no-ordinal-definable-copy clause to the pure arithmetic obstruction.
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`, `Scotts/Cohen/ProductScottReduction.lean`).
-- source:
--   https://github.com/elliotglazer/definable-saturated/blob/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts/Cohen/ProductScottReduction.lean#L108-L111

import Mathlib.ModelTheory.Satisfiability
import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_a3.hex_ac.Def_definable_saturated_scotts_51

open FirstOrder FirstOrder.Language
open scoped FirstOrder

theorem Scotts.Cohen.ProductScottReduction.isSatisfiable_scottCH_of_arithmetic_obstruction
    {I : Type} [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hobs : Scotts.Cohen.ProductScottReduction.ArithmeticObstruction I) :
    (Erdos501.FOL.ZFC ∪ {Scotts.FOL.ScottStatement.scottCHSentence}).IsSatisfiable := by
  sorry
