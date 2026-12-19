-- Prove2me | Theorems.hex_16.hex_ad.Thm_P06_ClausePathRealization
-- name    : P06_ClausePathRealization
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:49:42.591555+00:00
-- url     : https://prove2.me/theorems/16ad6b82-79b4-51cb-8c7c-2a7d0bb80644
-- title:
--   Every clause-implication walk has an exact algebraic path realization
-- statement:
--   Every specified implication induced by a unit or binary clause has an algebraically realized PathEdge with exactly the given source and target. Consequently every finite vertex-indexed walk consisting of such implications, including a zero-edge walk and repeated vertices or clauses, can be converted to an ImplicationPath with precisely the same formula and vertex sequence. This is a conditional realization theorem; it neither constructs an implication walk from unsatisfiability nor proves the two-versus-three signature classification.
-- source:
--   Constructive interface between the published local clause-edge bridge and balanced-path IPS model.

import Definitions.hex_51.hex_dd.Def_P06_ClausePathRealizationModel
open BalancedImplicationsLinearMass P06ClausePathRealization

theorem P06_ClausePathRealization {n m : ℕ} (f : CNF n m) :
    (∀ s t : Literal n, ClauseImplication f s t →
      ∃ e : PathEdge n m, e.source = s ∧ e.target = t ∧ e.realizes f) ∧
    (∀ (ℓ : ℕ) (vertex : Fin (ℓ + 1) → Literal n),
      PathUsesClauseImplications f vertex →
      ∃ p : ImplicationPath n m ℓ, p.formula = f ∧ p.vertex = vertex) := by sorry
