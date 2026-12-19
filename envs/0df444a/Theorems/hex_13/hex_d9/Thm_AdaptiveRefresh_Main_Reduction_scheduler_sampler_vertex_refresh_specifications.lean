-- Prove2me | Theorems.hex_13.hex_d9.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_vertex_refresh_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_vertex_refresh_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-18T16:22:35.206416+00:00
-- url     : https://prove2.me/theorems/13d93f26-8835-5c9a-b7d0-157bf887e6b3
-- title:
--   The sampler vertex refresh selects and installs the traced rows
-- statement:
--   The sampler vertex refresh selects and installs the traced rows.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_vertex_refresh_specifications :
  (∀ (alive : ℕ → Bool) (depth node : ℕ),
    activeTreeLeaves alive depth node =
      (List.range' (2^depth*node) (2^depth)).filter alive) ∧
  (∀ (n m : ℕ),
    DisjointSampledBases (canonicalSampledBases n m)) ∧
  (removeIncidentLoopCode.length = 93) ∧
  (∀ (tail : OnlineProgram),
    placedOnlineBlock
      (gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
        refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
        sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
        [ .core (.jump 250) ])
      removeIncidentLoopCode
      (refreshPrepGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 245) ++
        [ .core (.jump 32) ] ++ tail) =
      vertexRefreshProgram tail) ∧
  ((gapKernel.map OnlineInstruction.core ++ GuardedGapCollector.gapCollectorCode ++
      refreshAfterGapArith.map (OnlineInstruction.core ∘ relocateArithmetic 35) ++
      sampledBatchInsertKernel.map (OnlineInstruction.core ∘ relocateArithmetic 40) ++
      [OnlineInstruction.core (.jump 250)]).length = 152) ∧
  (∀ (tail : OnlineProgram)
    (b : SampledBases) (hdisj : DisjointSampledBases b)
    (G : Graph) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ)
    (alive : ℕ → Bool) (depth treeBase leafEdgeBase posStart gapScratchBase v len cap n m bk T : ℕ)
    (η p wNew : ℝ) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hinv : SampledGraphInv b G H halves w s.machine.nm s.machine.rm)
    (hb : SampledBaseRegs b s.machine.nr)
    (hvalid : ValidActiveTree s.machine.rm treeBase alive depth 1)
    (hv : v < b.n)
    (hpos_low : b.halfEdgeIdxBase + (2 * b.m + 1) ≤ posStart)
    (hleaf_low : b.edgeIdBase ≤ leafEdgeBase)
    (hleaf_hi : leafEdgeBase + 2 ^ (depth + 1) ≤ posStart)
    (hspace : posStart + len ≤ gapScratchBase)
    (htree_low : b.m ≤ treeBase)
    (htree_hi : treeBase + 2 ^ (depth + 1) ≤ gapScratchBase)
    (hlen : len = (activeTreeLeaves alive depth 1).length)
    (hcap : len ≤ cap)
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hpc : s.machine.pc = 152) (hh : s.machine.halted = false) (hd : s.done = false)
    (h0 : s.machine.nr 0 = 0) (h10 : s.machine.nr 10 = v)
    (h40 : s.machine.nr 40 = len) (h41 : s.machine.nr 41 = gapScratchBase)
    (h55 : s.machine.nr 55 = treeBase) (h56 : s.machine.nr 56 = depth)
    (h57 : s.machine.nr 57 = leafEdgeBase) (h58 : s.machine.nr 58 = posStart)
    (hrr20 : s.machine.rr 20 = wNew) (hrr40 : s.machine.rr 40 = p)
    (selectedEdges : List ℕ)
    (hedges : selectedEdges =
      (gapSelect p ω s.history.2.2.length 0 len).map
        (fun r => s.machine.nm (leafEdgeBase + (activeTreeLeaves alive depth 1)[r]?.getD 0)))
    (hnodup : selectedEdges.Nodup)
    (hinc : ∀ idx ∈ selectedEdges,
      idx < G.length ∧ (let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = v ∨ e.v = v)),
    let selected := gapSelect p ω s.history.2.2.length 0 len
    ∃ steps ≤ (5 + 93 * (halves v).length) + 5 +
        (19 + 18 * (cap.log2 + 1)) * (selected.length + 1) + 5 +
        (1 + selected.length * (87 + 9 * depth + (depth + 1) * (5 * depth + 10))) + 1,
      GapDrawTrace (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)
        s steps p ω s.history.2.2.length len ∧
      ∃ (H_rem : List ℕ) (halves' : ℕ → List ℕ) (w' : ℕ → ℝ),
      let a := (onlineStep (vertexRefreshProgram tail) n m bk T η G dec S ω)^[steps] s
      a.machine.pc = 250 ∧ a.machine.halted = false ∧ a.done = false ∧
      a.work = s.work + steps ∧
      a.history.2.2.length = s.history.2.2.length + GuardedGapCollector.draws p ω s.history.2.2.length len ∧
      a.history.1 = s.history.1 ∧ a.history.2.1 = s.history.2.1 ∧
      a.G = s.G ∧ a.outputs = s.outputs ∧ a.message = s.message ∧
      a.machine.nr 0 = 0 ∧
      (∀ r, 100 ≤ r → a.machine.nr r = s.machine.nr r) ∧
      (∀ r, 55 ≤ r → r < 60 → a.machine.nr r = s.machine.nr r) ∧
      (∀ r, 70 ≤ r → r < 90 → a.machine.nr r = s.machine.nr r) ∧
      a.machine.rr 20 = wNew ∧
      (∀ r, 70 ≤ r → a.machine.rr r = s.machine.rr r) ∧
      (∀ addr, b.edgeIdBase ≤ addr → addr < posStart → a.machine.nm addr = s.machine.nm addr) ∧
      (∀ addr, b.m ≤ addr → addr < gapScratchBase → a.machine.rm addr = s.machine.rm addr) ∧
      SampledGraphInv b G (H_rem ++ selectedEdges) halves' w' a.machine.nm a.machine.rm ∧
      H_rem.Perm (H.filter fun idx =>
        let e := G.getD idx ⟨0, 0, 0, 0⟩
        e.u ≠ v ∧ e.v ≠ v) ∧
      (∀ idx ∈ selectedEdges, w' idx = wNew) ∧
      (∀ idx ∉ selectedEdges, w' idx = w idx)) := by sorry

end AdaptiveRefresh.Main.Reduction
