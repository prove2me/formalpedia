-- Prove2me | Theorems.hex_14.hex_ac.Thm_DynApproxIdx_Main_delayed_dyadic_schedule
-- name    : DynApproxIdx.Main.delayed_dyadic_schedule
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:40:28.067076+00:00
-- url     : https://prove2.me/theorems/14ac3388-06a9-5375-b041-b30da86eeed4
-- title:
--   An exact logarithmic cover by completed blocks and a deletion catch-up schedule
-- statement:
--   After n insertions a computable list of at most three blocks per binary-logarithmic level and two recent entries partitions the whole insertion prefix. Every selected block has already seen two complete successor blocks. The schedule forwards arbitrary query results in exact insertion order. During catch-up a fresh deletion takes effect immediately and each new insertion discharges one pending deletion. The construction emits at most one valid physical deletion per event, and its physical live set is exactly current when the pending budget is exhausted.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, fully dynamic errata trees via deletion-only blocks.

import Definitions.hex_8b.hex_57.Def_DynApproxIdx_Main_DyadicCatchup

namespace DynApproxIdx.Main
open DynApproxIdx.Main DynApproxIdx.Main.DelayedDyadic DynApproxIdx.Main.DyadicCatchup

theorem delayed_dyadic_schedule (n : ℕ) :
    ((blocks n).flatMap entries ++ recent n = List.range n ∧
     (blocks n).length ≤ 3*(Nat.log 2 n + 1) ∧ (recent n).length ≤ 2 ∧
     ∀ b∈blocks n, (b.2+3)*2^b.1 ≤ n) ∧
    (∀ (select : ℕ → List ℕ),
      ((blocks n).flatMap (fun b => (entries b).flatMap select)) ++ (recent n).flatMap select =
        (List.range n).flatMap select) ∧
    (∀ (s : State) (es : List Event), Inv s → valid (visible s) es →
      let t := es.foldl step s
      RRValidFrom s.physical (commands s es) ∧
      (commands s es).foldl (fun (T : Set ℕ) o => o.apply T) s.physical = t.physical ∧
      (commands s es).length ≤ es.length ∧
      (∀ j, (command ((es.take j).foldl step s) (es[j]?.getD .tick)).length ≤ 1) ∧
      t.pending.length = s.pending.length - ticks es ∧
      (s.pending.length ≤ ticks es → t.physical = es.foldl update (visible s))) := by sorry
end DynApproxIdx.Main
