-- Prove2me | Theorems.hex_15.hex_9c.Thm_PvsNP_padded_qbf_clause_literal_selector
-- name    : PvsNP.padded_qbf_clause_literal_selector
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:17:02.613532+00:00
-- url     : https://prove2.me/theorems/159c686c-4a3b-5a70-96a2-aefefa7b5949
-- title:
--   Padding clause and literal selectors preserves CNF truth
-- statement:
--   A Boolean conjunction over finitely many clauses is true when every actual clause contains a true literal. Encode it as a universal choice of clause code followed by an existential choice of literal code. Give invalid clause codes the value true, and give missing literal codes within valid clauses the value false. If the clause codes cover the actual clauses and at least one literal code is available, the padded selector condition is equivalent to the original conjunction.
-- source:
--   Finite selector encoding for quantified Boolean formulas.

import Mathlib

theorem PvsNP.padded_qbf_clause_literal_selector {clauseCount clauseCodes literalCodes : ℕ}
    (enoughClauseCodes : clauseCount ≤ clauseCodes) (hasLiteralCode : 0 < literalCodes)
    (entry : Fin clauseCount → Fin literalCodes → Option Bool) :
    (∀ clause : Fin clauseCodes, ∃ literal : Fin literalCodes,
       (if valid : clause.val < clauseCount then
          (entry ⟨clause.val, valid⟩ literal).getD false
        else true) = true) ↔
      (∀ clause : Fin clauseCount, ∃ literal : Fin literalCodes,
        entry clause literal = some true) := by sorry
