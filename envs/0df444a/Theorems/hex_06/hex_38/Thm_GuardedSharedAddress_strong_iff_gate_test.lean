-- Prove2me | Theorems.hex_06.hex_38.Thm_GuardedSharedAddress_strong_iff_gate_test
-- name    : GuardedSharedAddress.strong_iff_gate_test
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T15:18:12.975911+00:00
-- url     : https://prove2.me/theorems/0638a22f-3c02-5704-8cc4-7bc2c10ecf23
-- title:
--   A gate-first criterion for strong unit-propagation backdoors with shared data blocks
-- statement:
--   Let $E$ be a CNF on address and auxiliary gate variables. The valid leaves are $e_i$, each uniquely activatable by a satisfying gate assignment. At leaf $i$ put an unsatisfiable binary CNF $H_i$: each clause has two different data variables, and data variables may be shared across leaves. Guard each such clause $C$ by $\neg e_i\lor C$. Fix any selected gate variables $G$ (auxiliary gates are allowed) and data variables $D$.
--
--   Let $K_i$ be the variables whose opposite literals are mutually reachable in the implication graph of $H_i$. For each assignment $\alpha$ to $G\cup D$, run unit propagation on $E$ under its gate restriction, adding the unit $\neg e_i$ whenever the data restriction falsifies a whole clause of $H_i$. Then
--
--   $$G\cup D\text{ is a strong UP backdoor}\quad\Longleftrightarrow\quad (\forall i,\ D\cap K_i\ne\varnothing)\;\land\;(\forall\alpha,\ \text{gate UP conflicts or forces some } e_i).$$
--
--   Strong means that every assignment to the selected variables makes full unit propagation refute the guarded CNF. The criterion tests a fixed set, not the minimum size of such a set.
-- source:
--   Original shared-address guarded 2-CNF study, fixed-selection theorem and contradictory-component criterion, 2 December 2026.

import Definitions.hex_ef.hex_b8.Def_GuardedUPBackdoors

theorem GuardedSharedAddress.strong_iff_gate_test :
    ∀ {g d m : Nat} (S : GuardedUPBackdoors.Address g d m),
    GuardedUPBackdoors.Isolates S → GuardedUPBackdoors.UnsatBlocks S →
    ∀ (G : Finset (Fin g)) (D : Finset (Fin d)),
    GuardedUPBackdoors.Strong S G D ↔ GuardedUPBackdoors.Hits S D ∧ GuardedUPBackdoors.GateTest S G D := by sorry
