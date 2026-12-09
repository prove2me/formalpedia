-- Prove2me | Theorems.hex_2b.hex_65.Thm_DynApproxIdx_Main_measured_splice_repair_schedule
-- name    : DynApproxIdx.Main.measured_splice_repair_schedule
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:30:50.41934+00:00
-- url     : https://prove2.me/theorems/2b65b59e-8059-5b52-8244-b6994edde124
-- title:
--   Output-sensitive companion repair schedule over a newly allocated 13-word splice region
-- statement:
--   Given companion data on the old frontier, the actual two-phase sweeps from the new root select only real reachable records, finish the root, and produce a valid child-before-parent build order with no more distinct callback addresses than the number of fresh words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_e3.hex_c2.Def_DynApproxIdx_Main_MeasuredCompanionSweep

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredCompanionSweep

theorem measured_splice_repair_schedule (B R lo hi p h : ℕ) (m : ℕ→ℕ) (old : Finset ℕ) :
    (∀ (t : SignatureArena.Bin),SignatureArena.placed B R hi m p t → lo ≤ hi → previous m lo old p t → depth t ≤ h →
      let a:=demands m lo hi p h
      let d:=repair m lo hi p h old
      p∈d.done ∧ a ⊆ nodes m p t ∧ Legal m lo hi a old d.callsRev.reverse d.done ∧
      d.callsRev.Nodup ∧ d.callsRev.length ≤ hi-lo ∧ d.done=old∪d.callsRev.toFinset) ∧
    ∀ (t : OrderedNameTable.Node),MeasuredSequence.Good OrderedNameTable.orderOps h t → depth (SignatureArena.encode t) ≤ 2*h := by sorry

end DynApproxIdx.Main
