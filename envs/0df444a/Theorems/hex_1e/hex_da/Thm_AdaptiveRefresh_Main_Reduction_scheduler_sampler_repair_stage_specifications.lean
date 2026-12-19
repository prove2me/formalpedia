-- Prove2me | Theorems.hex_1e.hex_da.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_repair_stage_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_repair_stage_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-18T16:24:38.925833+00:00
-- url     : https://prove2.me/theorems/1eda204f-e415-5264-8ac6-aec5b4fa4958
-- title:
--   The sampler repair preserves the trace through its remaining stages
-- statement:
--   The sampler repair preserves the trace through its remaining stages.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

set_option autoImplicit false

open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_repair_stage_specifications :
  (∀ {step s k draw pc test} (h : DrawTick step s k draw pc test)
    {z : InteractionState} {before total : ℕ} (he : step^[before] z = s) (hk : k+before ≤ total),
    DrawTick step z total draw pc test) ∧
  (∀ (K : ℕ),
    repairBefore684 K ++ (vertexRefreshProgram []).map (OnlinePlacement.relocateOnline 684) ++ ([.core (.natAdd 10 150 0)] ++
  refreshPostCode.map (OnlineInstruction.core ∘ relocateArithmetic 935) ++
  [.core (.jump 532)] ++ yieldSubroutine) =
      sampledRefreshProgram K) ∧
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s t2 : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score est' : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (ht2_pc : t2.machine.pc = 643) (ht2_hh : t2.machine.halted = false) (ht2_hd : t2.done = false)
    (ht2_hist : t2.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length]))
    (ht2_G : t2.G = s.G) (ht2_out : t2.outputs = s.outputs) (ht2_msg : t2.message = s.message)
    (ht2_nr : ∀ r, r ≠ 10 → r ≠ 21 → r ≠ 22 → (r < 60 ∨ (67 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 150 →
      t2.machine.nr r = s.machine.nr r)
    (ht2_10 : t2.machine.nr 10 = u.val) (ht2_150 : t2.machine.nr 150 = u.val)
    (ht2_rr : ∀ r, r < 60 ∨ (66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81) → t2.machine.rr r = s.machine.rr r)
    (ht2_below_s : ∀ addr < s.machine.nr 135, t2.machine.nm addr = s.machine.nm addr ∧ t2.machine.rm addr = s.machine.rm addr)
    (hheap1 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 135) est' t2.machine.nm t2.machine.rm)
    (ht2_degHeap : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score t2.machine.nm t2.machine.rm),
    let b := canonicalSampledBases n m
    let d := (max 2 m).log2 + 1
    let width := 2 ^ d
    let stride := 2 * width
    let table := s.machine.nr 151
    let leaf := table + n
    let dense := leaf + stride
    let links := dense + m
    let arena := links + stride
    let treeBase := vertexTreeBase (s.machine.nr 153) d u.val
    let posStart := s.machine.nr 137 + (2 * m + 2)
    let gapScratchBase := posStart + (m + 2)
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let bound1a2 := (6 * (halves u.val).length + (d + 1) * (5 * d + 10) + 25) + 3
    ∃ k1a2 ≤ bound1a2, ∃ t4 : InteractionState,
      t4 = (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)^[k1a2] t2 ∧
      t4.machine.pc = 836 ∧ t4.machine.halted = false ∧ t4.done = false ∧
      t4.work = t2.work + k1a2 ∧
      t4.history = t2.history ∧
      t4.G = s.G ∧ t4.outputs = s.outputs ∧ t4.message = s.message ∧
      SampledGraphInv b G H halves w t4.machine.nm t4.machine.rm ∧
      SampledBaseRegs b t4.machine.nr ∧
      ValidActiveTree t4.machine.rm treeBase (incidentForestMask G d liveBool u.val) d 1 ∧
      t4.machine.nr 0 = 0 ∧ t4.machine.nr 10 = u.val ∧
      t4.machine.nr 40 = (incident ref.live u.val).length ∧
      t4.machine.nr 41 = gapScratchBase ∧
      t4.machine.nr 55 = treeBase ∧ t4.machine.nr 56 = d ∧
      t4.machine.nr 57 = leaf ∧ t4.machine.nr 58 = posStart ∧
      t4.machine.nr 147 = s.machine.nr 137 + (halves u.val).length ∧
      t4.machine.nr 150 = u.val ∧
      (∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
        t4.machine.nr r = s.machine.nr r) ∧
      t4.machine.rr 20 = p⁻¹ ∧ t4.machine.rr 40 = 1 - p ∧ t4.machine.rr 131 = p ∧
      t4.machine.rr 140 = 8 * initialMaxDegree n G ∧
      t4.machine.rr 141 = η * initialMaxDegree n G / 2 ∧
      MaxHeapInv n width (s.machine.nr 135) est' t4.machine.nm t4.machine.rm ∧
      MaxHeapInv n width (s.machine.nr 136) score t4.machine.nm t4.machine.rm ∧
      (∀ (i : ℕ) (hi : i < (halves u.val).length),
        t4.machine.nm (s.machine.nr 137 + i) = (halves u.val)[i]'hi) ∧
      (∀ addr, b.edgeIdBase ≤ addr → addr < s.machine.nr 135 →
        t4.machine.nm addr = s.machine.nm addr) ∧
      (∀ addr, m ≤ addr → addr < s.machine.nr 135 →
        t4.machine.rm addr = s.machine.rm addr)) ∧
  (∀ (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s t4 : InteractionState) (H : List ℕ) (halves : ℕ → List ℕ) (w : ℕ → ℝ) (liveBool : ℕ → Bool)
    (ref : RefreshState n) (u : Fin n) (score est' : Fin n → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m) (hw : ∀ e ∈ G, e.weight = 1)
    (hη : 0 < η) (hdense : n < G.length)
    (hnp : budgetSamplingRate K m η (initialMaxDegree n G) ≠ 1)
    (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1)
    (hinv_base : SampledLoopCore K n m T η G { s with machine := { s.machine with pc := 532 } }
      H halves w liveBool ref)
    (ht4_pc : t4.machine.pc = 836) (ht4_hh : t4.machine.halted = false) (ht4_hd : t4.done = false)
    (ht4_hist : t4.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length]))
    (ht4_G : t4.G = s.G) (ht4_out : t4.outputs = s.outputs) (ht4_msg : t4.message = s.message)
    (ht4_inv : SampledGraphInv (canonicalSampledBases n m) G H halves w t4.machine.nm t4.machine.rm)
    (ht4_bases : SampledBaseRegs (canonicalSampledBases n m) t4.machine.nr)
    (ht4_valid : ValidActiveTree t4.machine.rm
      (vertexTreeBase (s.machine.nr 153) ((max 2 m).log2 + 1) u.val)
      (incidentForestMask G ((max 2 m).log2 + 1) liveBool u.val) ((max 2 m).log2 + 1) 1)
    (ht4_nr0 : t4.machine.nr 0 = 0) (ht4_nr10 : t4.machine.nr 10 = u.val)
    (ht4_nr40 : t4.machine.nr 40 = (incident ref.live u.val).length)
    (ht4_nr41 : t4.machine.nr 41 = s.machine.nr 137 + (2 * m + 2) + (m + 2))
    (ht4_nr55 : t4.machine.nr 55 = vertexTreeBase (s.machine.nr 153) ((max 2 m).log2 + 1) u.val)
    (ht4_nr56 : t4.machine.nr 56 = (max 2 m).log2 + 1)
    (ht4_nr57 : t4.machine.nr 57 = s.machine.nr 151 + n)
    (ht4_nr58 : t4.machine.nr 58 = s.machine.nr 137 + (2 * m + 2))
    (ht4_nr147 : t4.machine.nr 147 = s.machine.nr 137 + (halves u.val).length)
    (ht4_nr150 : t4.machine.nr 150 = u.val)
    (ht4_nr100 : ∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
      t4.machine.nr r = s.machine.nr r)
    (ht4_rr20 : t4.machine.rr 20 = (budgetSamplingRate K m η (initialMaxDegree n G))⁻¹)
    (ht4_rr40 : t4.machine.rr 40 = 1 - budgetSamplingRate K m η (initialMaxDegree n G))
    (ht4_rr131 : t4.machine.rr 131 = budgetSamplingRate K m η (initialMaxDegree n G))
    (ht4_rr140 : t4.machine.rr 140 = 8 * initialMaxDegree n G)
    (ht4_rr141 : t4.machine.rr 141 = η * initialMaxDegree n G / 2)
    (hheap1_t4 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 135) est' t4.machine.nm t4.machine.rm)
    (hheap_deg_t4 : MaxHeapInv n (2 ^ ((max 2 m).log2 + 1)) (s.machine.nr 136) score t4.machine.nm t4.machine.rm)
    (hbuf_t4 : ∀ (i : ℕ) (hi : i < (halves u.val).length),
      t4.machine.nm (s.machine.nr 137 + i) = (halves u.val)[i]'hi)
    (ht4_nm_lo : ∀ addr, (canonicalSampledBases n m).edgeIdBase ≤ addr → addr < s.machine.nr 135 →
      t4.machine.nm addr = s.machine.nm addr)
    (ht4_rm_lo : ∀ addr, m ≤ addr → addr < s.machine.nr 135 →
      t4.machine.rm addr = s.machine.rm addr),
    let d := (max 2 m).log2 + 1
    let p := budgetSamplingRate K m η (initialMaxDegree n G)
    let len := (incident ref.live u.val).length
    let drawsGap := GuardedGapCollector.draws (1 - p) ω (s.history.2.2.length + 1) len
    let selected := gapSelect (1 - p) ω (s.history.2.2.length + 1) 0 len
    let bound1b := ((5 + 93 * (halves u.val).length) + 5 +
      (19 + 18 * (m.log2 + 1)) * (selected.length + 1) + 5 +
      (1 + selected.length * (87 + 9 * d + (d + 1) * (5 * d + 10))) + 1) + 1
    ∃ k1b ≤ bound1b, (∀ j rem, GapDrawAt (1-p) ω (s.history.2.2.length+1) len j rem →
      DrawTick (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω) t4 k1b j 717 (fun z => z.machine.nr 40 = rem)) ∧ ∃ H_rem selectedEdges : List ℕ, ∃ halves' : ℕ → List ℕ, ∃ w' : ℕ → ℝ,
      ∃ t6 : InteractionState,
      t6 = (onlineStep (sampledRefreshProgram K) n m 0 T η G true S ω)^[k1b] t4 ∧
      t6.machine.pc = 935 ∧ t6.machine.halted = false ∧ t6.done = false ∧
      t6.work = t4.work + k1b ∧
      t6.history.1 = s.history.1 ∧ t6.history.2.1 = s.history.2.1 ∧
      t6.history.2.2.length = s.history.2.2.length + (1 + drawsGap) ∧
      t6.G = s.G ∧ t6.outputs = s.outputs ∧ t6.message = s.message ∧
      t6.machine.nr 0 = 0 ∧ t6.machine.nr 10 = u.val ∧
      t6.machine.nr 147 = s.machine.nr 137 + (halves u.val).length ∧
      (∀ r, 100 ≤ r → r ≠ 144 → r ≠ 145 → r ≠ 146 → r ≠ 147 → r ≠ 150 →
        t6.machine.nr r = s.machine.nr r) ∧
      t6.machine.rr 20 = p⁻¹ ∧ t6.machine.rr 131 = p ∧
      t6.machine.rr 140 = 8 * initialMaxDegree n G ∧
      t6.machine.rr 141 = η * initialMaxDegree n G / 2 ∧
      SampledGraphInv (canonicalSampledBases n m) G (H_rem ++ selectedEdges) halves' w' t6.machine.nm t6.machine.rm ∧
      H_rem.Perm (H.filter (fun idx =>
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u ≠ u.val ∧ e.v ≠ u.val)) ∧
      (∀ j ∈ selectedEdges, w' j = p⁻¹) ∧
      (∀ j ∉ selectedEdges, w' j = w j) ∧
      selectedEdges.length = selected.length ∧
      (selectedEdges.map (fun i => G.getD i ⟨0,0,0,0⟩) =
        selected.map (fun r => (incident ref.live u.val).getD r ⟨0,0,0,0⟩)) ∧
      (∀ idx ∈ selectedEdges, idx < G.length ∧ liveBool idx = true ∧
        let e := G.getD idx ⟨0, 0, 0, 0⟩; e.u = u.val ∨ e.v = u.val) ∧
      MaxHeapInv n (2 ^ d) (s.machine.nr 135) est' t6.machine.nm t6.machine.rm ∧
      MaxHeapInv n (2 ^ d) (s.machine.nr 136) score t6.machine.nm t6.machine.rm ∧
      (∀ (i : ℕ) (hi : i < (halves u.val).length),
        t6.machine.nm (s.machine.nr 137 + i) = (halves u.val)[i]'hi) ∧
      (∀ addr, (canonicalSampledBases n m).edgeIdBase ≤ addr → addr < s.machine.nr 135 →
        t6.machine.nm addr = s.machine.nm addr) ∧
      (∀ addr, m ≤ addr → addr < s.machine.nr 135 →
        t6.machine.rm addr = s.machine.rm addr)) := by sorry

end AdaptiveRefresh.Main.Reduction
