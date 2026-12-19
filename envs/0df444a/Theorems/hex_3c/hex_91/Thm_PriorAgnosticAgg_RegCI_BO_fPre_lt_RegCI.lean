-- Prove2me | Theorems.hex_3c.hex_91.Thm_PriorAgnosticAgg_RegCI_BO_fPre_lt_RegCI
-- name    : PriorAgnosticAgg.RegCI_BO_fPre_lt_RegCI
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:49:35.035129+00:00
-- url     : https://prove2.me/theorems/3c91588f-f0b2-5b98-9b95-e60a154e0411
-- title:
--   Strict separation: $\mathrm{Reg}_{\Pi^{CI}\cap\Pi^{BO}}[f_{pre}]<\mathrm{Reg}_{\Pi^{CI}}[f]$ for every $f$
-- statement:
--   **Strict separation: conditional independence alone is harder than conditional independence plus Blackwell order.** For every aggregation function $f$, i.e. every $f$ mapping $[0,1]^2$ into $[0,1]$ (no regularity assumed),
--   $$
--   \mathrm{Reg}_{\Pi^{CI}\cap\Pi^{BO}}[f_{pre}]\;<\;\mathrm{Reg}_{\Pi^{CI}}[f],
--   $$
--   where $f_{pre}$ is the precision-weighted average scheme of Corollary 4.1 and both suprema range over structures with an unknown binary state space.
--
--   Numerically, the left side equals $\frac{5\sqrt5-11}{8}\approx0.02254$, while by Theorem 3.4 the right side is at least $\frac{31}{1326}\approx0.02338$. So no aggregator can match on the full conditionally independent class what $f_{pre}$ guarantees once one expert is also known to be sufficient. This is the analogue, for the pair of classes $\Pi^{CI}\supseteq\Pi^{CI}\cap\Pi^{BO}$, of the paper's strict separation between the unknown-state and known-state CI problems (p. 2).
--
--   **Formalization Note** `RegCI f` and `Reg f (IsCI ∧ IsBlackwellOrdered)` are suprema in `EReal`; `IsAggFn f` is the platform's admissibility predicate for aggregation functions.
-- source:
--   arXiv:2604.24517v2, Theorem 3.4 (p. 13), Corollary 4.1 (p. 17), and the separation discussion on p. 2

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem RegCI_BO_fPre_lt_RegCI (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) :
    Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered) < RegCI.{u} f := by sorry
end PriorAgnosticAgg
