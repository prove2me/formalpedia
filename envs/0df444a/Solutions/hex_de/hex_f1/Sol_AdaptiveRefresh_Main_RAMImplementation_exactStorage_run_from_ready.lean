-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.exactStorage_run_from_ready
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T21:11:07.90301+00:00
-- url     : https://prove2.me/submissions/1a62504c-0bb0-40e4-8d56-33cad175eefe

import Definitions.hex_72.hex_0a.Def_AdaptiveRefresh_Main_RAMExactState

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

namespace ExactStorageProofs

def exactOutputHead (i : ℕ) : ℕ := i + i + i + 1

theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

def exactDeleteRegisters (base id : ℕ) : ℕ → ℕ
  | 1 => 1
  | 2 => base
  | 3 => id
  | _ => 0

def exactDeleteMemory (nm : ℕ → ℕ) (base id : ℕ) : ℕ → ℕ :=
  let count := nm 0
  let pos := nm (base + id)
  let tail := exactOutputHead (count - 1)
  let hole := exactOutputHead (pos - 1)
  let movedId := nm tail
  Function.update
    (Function.update
      (Function.update
        (Function.update (Function.update nm hole movedId) (hole + 1) (nm (tail + 1)))
        (hole + 1 + 1) (nm (tail + 1 + 1)))
      (base + movedId) pos)
    0 (count - 1)

private theorem exactDeleteKernel_cost : exactDeleteKernel.length = 24 := rfl

theorem exactDeleteKernel_correct (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id : ℕ) :
    let s : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let s' := (arithmeticStep exactDeleteKernel)^[exactDeleteKernel.length] s
    s'.nm = exactDeleteMemory nm base id ∧ s'.rm = rm ∧
      s'.pc = exactDeleteKernel.length ∧ s'.halted = false := by
  simp [exactDeleteKernel_cost, Function.iterate_succ_apply', arithmeticStep, exactDeleteKernel,
    exactDeleteRegisters, exactDeleteMemory, exactOutputHead, Function.update_apply]

theorem exactDeleteMemory_count (nm : ℕ → ℕ) (base id : ℕ) :
    exactDeleteMemory nm base id 0 = nm 0 - 1 := by
  simp [exactDeleteMemory]

theorem exactDeleteMemory_output_cells (nm : ℕ → ℕ) (base id j k field : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1)
    (hj : j < nm 0) (hk : k < nm 0 - 1) (hf : field < 3) :
    exactDeleteMemory nm base id (3*k + 1 + field) =
      nm (3 * (if k = j then nm 0 - 1 else k) + 1 + field) := by
  have hz : 3*k + 1 + field ≠ 0 := by omega
  have hsep (moved : ℕ) : 3*k + 1 + field ≠ base + moved := by omega
  have hd (moved : ℕ) : base + moved ≠ 3*k + 1 + field := (hsep moved).symm
  simp only [exactDeleteMemory, hpos, Nat.add_sub_cancel, exactOutputHead_eq,
    Function.update_apply, Ne.symm hz, if_false, hd]
  by_cases hkj : k = j
  · subst k
    have hfield : field = 0 ∨ field = 1 ∨ field = 2 := by omega
    rcases hfield with rfl | rfl | rfl <;> simp <;> omega
  · have h0 : 3*j + 1 ≠ 3*k + 1 + field := by omega
    have h1 : 3*j + 1 + 1 ≠ 3*k + 1 + field := by omega
    have h2 : 3*j + 1 + 1 + 1 ≠ 3*k + 1 + field := by omega
    simp [hkj, h0.symm, h1.symm, h2.symm, hsep]

theorem exactDeleteMemory_dictionary (nm : ℕ → ℕ) (base id j query : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1)
    (hj : j < nm 0) :
    exactDeleteMemory nm base id (base + query) =
      if query = nm (3 * (nm 0 - 1) + 1) then j + 1 else nm (base + query) := by
  have h0 : 3*j + 1 ≠ base + query := by omega
  have h1 : 3*j + 1 + 1 ≠ base + query := by omega
  have h2 : 3*j + 1 + 1 + 1 ≠ base + query := by omega
  have hz : 0 ≠ base + query := by omega
  have hb : base ≠ 0 := by omega
  simp [exactDeleteMemory, hpos, exactOutputHead_eq, Function.update_apply, h0.symm, h1.symm,
    h2.symm, hz.symm, hb]

/-- The deletion writes one packed slot and shortens the output. Weights equal to
one are already stored in every live slot, so moving the natural fields suffices. -/
theorem exactDeleteKernel_readOutput (nm : ℕ → ℕ) (rm : ℕ → ℝ) (base id j : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1)
    (hj : j < nm 0) (hw : ∀ i < nm 0, rm i = 1) :
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
    let final := (arithmeticStep exactDeleteKernel)^[exactDeleteKernel.length] initial
    (readOutput final).length = (readOutput initial).length - 1 ∧
    ∀ k < nm 0 - 1, (readOutput final)[k]? = (readOutput initial)[if k = j then nm 0 - 1 else k]? := by
  dsimp only
  have h := exactDeleteKernel_correct nm rm base id
  dsimp only at h
  let init : ArithmeticState := {nr := exactDeleteRegisters base id, nm := nm, rm := rm}
  let f := (arithmeticStep exactDeleteKernel)^[exactDeleteKernel.length] init
  change (readOutput f).length = (readOutput init).length - 1 ∧
    ∀ k < nm 0 - 1, (readOutput f)[k]? = (readOutput init)[if k = j then nm 0 - 1 else k]?
  have he : f.nm = exactDeleteMemory nm base id := h.1
  have hr : f.rm = rm := h.2.1
  refine ⟨by simp [readOutput, init, he, exactDeleteMemory_count], ?_⟩
  intro k hk
  let q := if k = j then nm 0 - 1 else k
  have hq : q < nm 0 := by unfold q; split <;> omega
  change (readOutput f)[k]? = (readOutput init)[q]?
  simp only [readOutput, init, he, hr, exactDeleteMemory_count, List.getElem?_map,
    List.getElem?_range, hk, hq, if_true, Option.map_some, Option.some.injEq]
  have h0 := exactDeleteMemory_output_cells nm base id j k 0 hbase hpos hj hk (by decide)
  have h1 := exactDeleteMemory_output_cells nm base id j k 1 hbase hpos hj hk (by decide)
  have h2 := exactDeleteMemory_output_cells nm base id j k 2 hbase hpos hj hk (by decide)
  change exactDeleteMemory nm base id (3*k+1+0) = nm (3*q+1+0) at h0
  change exactDeleteMemory nm base id (3*k+1+1) = nm (3*q+1+1) at h1
  change exactDeleteMemory nm base id (3*k+1+2) = nm (3*q+1+2) at h2
  rw [Nat.add_zero, Nat.add_zero] at h0
  rw [show 3*k+1+1 = 3*k+2 by omega, show 3*q+1+1 = 3*q+2 by omega] at h1
  rw [show 3*k+1+2 = 3*k+3 by omega, show 3*q+1+2 = 3*q+3 by omega] at h2
  rw [h0, h1, h2, hw k (by omega), hw q hq]

theorem exactStorage_yield_outputs (n m T : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hpc : s.machine.pc = exactStorageYieldAddress) (hdone : s.done = false)
    (hhalt : s.machine.halted = false) :
    (onlineStep exactStorageOnlineProgram n m 0 T η G true S ω s).outputs =
      s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] := by
  have hcode : exactStorageOnlineProgram[exactStorageYieldAddress]? = some .yield := rfl
  simp only [onlineStep, hdone, hhalt, Bool.false_eq_true, or_self, if_false, hpc, hcode]
  split <;> try rfl
  split <;> rfl

/-- Execute the update read, the charged deletion kernel, and the jump to yield.
The live graph has already been updated by the environment. -/
theorem exactStorageUpdateBlock_correct
    (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (base id : ℕ)
    (hpc : s.machine.pc = exactStorageYieldAddress + 1)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (h2 : s.machine.nr 2 = base)
    (hmsg : s.message = ([1, id], []))
    (hdone : s.done = false) (hhalt : s.machine.halted = false) :
    let s' := (onlineStep exactStorageOnlineProgram n m 0 T η G true S ω)^[26] s
    s'.machine.pc = exactStorageYieldAddress ∧
    s'.machine.nm = exactDeleteMemory s.machine.nm base id ∧
    s'.machine.rm = s.machine.rm ∧
    s'.machine.nr 0 = 0 ∧ s'.machine.nr 1 = 1 ∧ s'.machine.nr 2 = base ∧
    s'.machine.halted = false ∧ s'.done = false ∧
    s'.work = s.work + 26 ∧ s'.G = s.G ∧ s'.outputs = s.outputs ∧ s'.history = s.history := by
  simp [Function.iterate_succ_apply', onlineStep, exactStorageOnlineProgram, exactStorageYieldAddress,
    exactStorageCopyEdge, exactStorageInit, exactDeleteKernel, arithmeticStep, exactDeleteMemory,
    exactOutputHead, hpc, h0, h1, h2, hmsg, hdone, hhalt]

theorem exactDeleteMemory_preserves_index (nm : ℕ → ℕ) (base id j : ℕ)
    (hbase : 3 * nm 0 < base) (hpos : nm (base + id) = j + 1) (hj : j < nm 0)
    (hdict : ∀ i < nm 0, nm (base + nm (3 * i + 1)) = i + 1) :
    ∀ i < exactDeleteMemory nm base id 0,
      exactDeleteMemory nm base id (base + exactDeleteMemory nm base id (3 * i + 1)) = i + 1 := by
  intro i hi
  rw [exactDeleteMemory_count] at hi
  have hi' : i < nm 0 := by omega
  have hl : nm 0 - 1 < nm 0 := by omega
  have hcell := exactDeleteMemory_output_cells nm base id j i 0 hbase hpos hj hi (by decide)
  simp only [Nat.add_zero] at hcell
  rw [hcell, exactDeleteMemory_dictionary nm base id j _ hbase hpos hj]
  by_cases hij : i = j
  · simp [hij]
  · have hne : nm (3 * i + 1) ≠ nm (3 * (nm 0 - 1) + 1) := by
      intro heq
      have ha := hdict i hi'
      have hb := hdict (nm 0 - 1) hl
      rw [heq, hb] at ha
      omega
    simp [hij, hne, hdict i hi']

private def swapDeleteIndex (len slot i : ℕ) : ℕ :=
  if i = slot then len - 1 else i

private theorem swapDeleteIndex_in_range {len slot i : ℕ} (h : slot < len) (hi : i < len - 1) :
    swapDeleteIndex len slot i < len ∧ swapDeleteIndex len slot i ≠ slot := by
  unfold swapDeleteIndex
  split <;> omega

private theorem swapDeleteIndex_injective {len slot i j : ℕ}
    (hi : i < len - 1) (hj : j < len - 1)
    (h : swapDeleteIndex len slot i = swapDeleteIndex len slot j) : i = j := by
  unfold swapDeleteIndex at h
  split at h <;> split at h <;> omega

private theorem swapDeleteIndex_surjective {len slot j : ℕ}
    (hslot : slot < len) (hj : j < len) (hne : j ≠ slot) :
    ∃ i < len - 1, swapDeleteIndex len slot i = j := by
  by_cases hj' : j = len - 1
  · exact ⟨slot, by omega, by simp [swapDeleteIndex, hj']⟩
  · exact ⟨j, by omega, by simp [swapDeleteIndex, hne]⟩

theorem swapDelete_perm_filter (pre post : Graph) (slot id : ℕ)
    (hslot : slot < pre.length) (hId : (pre[slot]?).map Edge.id = some id)
    (hnd : (pre.map Edge.id).Nodup)
    (hlen : post.length = pre.length - 1)
    (hslots : ∀ i < post.length, post[i]? = pre[swapDeleteIndex pre.length slot i]?) :
    post.Perm (pre.filter (fun e => e.id ≠ id)) := by
  classical
  have hpre := List.Nodup.of_map Edge.id hnd
  have hmatch (j : ℕ) (hj : j < pre.length) : pre[j].id = id ↔ j = slot := by
    have hh : pre[slot].id = id := by simpa [List.getElem?_eq_getElem hslot] using hId
    rw [← hh]
    have hj' : j < (pre.map Edge.id).length := by simpa using hj
    have hs' : slot < (pre.map Edge.id).length := by simpa using hslot
    have he := hnd.getElem_inj_iff (i := j) (j := slot) (hi := hj') (hj := hs')
    simpa only [List.getElem_map] using he
  have hpost : post.Nodup := by
    apply List.nodup_iff_getElem?_ne_getElem?.mpr
    intro a b hab hb h
    have ha : a < post.length := hab.trans hb
    rw [hlen] at ha hb
    have ha' := (swapDeleteIndex_in_range hslot ha).1
    have hb' := (swapDeleteIndex_in_range hslot hb).1
    rw [hslots a (by rwa [hlen]), hslots b (by rwa [hlen]),
        List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb', Option.some.injEq] at h
    exact (Nat.ne_of_lt hab) (swapDeleteIndex_injective ha hb (hpre.getElem_inj_iff.mp h))
  apply (List.perm_ext_iff_of_nodup hpost (hpre.filter _)).mpr
  intro e
  constructor
  · intro he
    obtain ⟨i, he'⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp he'
    rw [hslots i hi] at he'
    have hk := swapDeleteIndex_in_range hslot (by rwa [← hlen] : i < pre.length - 1)
    rw [List.getElem?_eq_getElem hk.1, Option.some.injEq] at he'
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · rw [← he']
      exact List.getElem_mem hk.1
    · exact decide_eq_true (fun h => hk.2 ((hmatch _ hk.1).mp (he' ▸ h)))
  · intro he
    obtain ⟨hmem, hne⟩ := List.mem_filter.mp he
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨hj', hval⟩ := List.getElem?_eq_some_iff.mp hj
    have hne' : j ≠ slot := by
      intro heq
      have hh : e.id ≠ id := of_decide_eq_true hne
      apply hh
      rw [← hval]
      exact (hmatch j hj').mpr heq
    obtain ⟨i, hi, hsource⟩ := swapDeleteIndex_surjective hslot hj' hne'
    exact List.mem_iff_getElem?.mpr ⟨i, by rw [hslots i (by rwa [hlen]), hsource, hj]⟩

theorem exactDeleteKernel_delivers_deletion (s : ArithmeticState) (base id slot : ℕ)
    (hbase : 3 * s.nm 0 < base) (hpos : s.nm (base + id) = slot + 1)
    (hslot : slot < s.nm 0) (hw : ∀ i < s.nm 0, s.rm i = 1)
    (hId : ((readOutput s)[slot]?).map Edge.id = some id)
    (hnd : ((readOutput s).map Edge.id).Nodup) :
    let initial : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
    let final := (arithmeticStep exactDeleteKernel)^[exactDeleteKernel.length] initial
    (readOutput final).Perm ((readOutput s).filter fun e => e.id ≠ id) := by
  let start : ArithmeticState := {nr := exactDeleteRegisters base id, nm := s.nm, rm := s.rm}
  let finish := (arithmeticStep exactDeleteKernel)^[exactDeleteKernel.length] start
  change (readOutput finish).Perm ((readOutput s).filter fun e => e.id ≠ id)
  have hr := exactDeleteKernel_readOutput s.nm s.rm base id slot hbase hpos hslot hw
  change (readOutput finish).length = (readOutput start).length - 1 ∧
    ∀ k < s.nm 0 - 1, (readOutput finish)[k]? =
      (readOutput start)[if k = slot then s.nm 0 - 1 else k]? at hr
  have hread : readOutput start = readOutput s := rfl
  rw [hread] at hr
  have hlen : (readOutput s).length = s.nm 0 := by simp [readOutput]
  apply swapDelete_perm_filter (readOutput s) _ slot id (by rwa [hlen]) hId hnd hr.1
  intro i hi
  have hi' : i < s.nm 0 - 1 := by rwa [hr.1, hlen] at hi
  simpa only [swapDeleteIndex, hlen] using hr.2 i hi'

theorem exactStorage_update_refinement (n m T : ℕ) (η : ℝ) (G prior : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (base id j : ℕ)
    (hpc : s.machine.pc = exactStorageYieldAddress + 1)
    (h0 : s.machine.nr 0 = 0) (h1 : s.machine.nr 1 = 1) (h2 : s.machine.nr 2 = base)
    (hmsg : s.message = ([1, id], []))
    (hdone : s.done = false) (hhalt : s.machine.halted = false)
    (hbase : 3 * s.machine.nm 0 < base)
    (hpos : s.machine.nm (base + id) = j + 1) (hj : j < s.machine.nm 0)
    (hid : ((readOutput s.machine)[j]?).map Edge.id = some id)
    (hweights : ∀ i < s.machine.nm 0, s.machine.rm i = 1)
    (hOld : (readOutput s.machine).Perm prior) (hPrior : ValidGraph n prior)
    (hGraph : s.G = prior.filter (fun e => e.id ≠ id)) :
    let s' := (onlineStep exactStorageOnlineProgram n m 0 T η G true S ω)^[26] s
    s'.machine.pc = exactStorageYieldAddress ∧
      (readOutput s'.machine).Perm s'.G ∧ s'.work = s.work + 26 ∧ s'.outputs = s.outputs := by
  let s' := (onlineStep exactStorageOnlineProgram n m 0 T η G true S ω)^[26] s
  obtain ⟨hpc', hnm, hrm, _, _, _, _, _, hwork, hG, houts, _⟩ :=
    exactStorageUpdateBlock_correct n m T η G S ω s base id hpc h0 h1 h2 hmsg hdone hhalt
  let q : ArithmeticState :=
    (arithmeticStep exactDeleteKernel)^[exactDeleteKernel.length]
      {nr := exactDeleteRegisters base id, nm := s.machine.nm, rm := s.machine.rm}
  have hKernel := exactDeleteKernel_correct s.machine.nm s.machine.rm base id
  have hnmQ : q.nm = exactDeleteMemory s.machine.nm base id := hKernel.1
  have hrmQ : q.rm = s.machine.rm := hKernel.2.1
  have hread : readOutput s'.machine = readOutput q := by
    change s'.machine.nm = _ at hnm
    change s'.machine.rm = _ at hrm
    simp [readOutput, hnm, hrm, hnmQ, hrmQ]
  have hDelete := exactDeleteKernel_delivers_deletion s.machine base id j hbase hpos hj hweights
    hid ((hOld.map Edge.id).nodup_iff.mpr hPrior.1)
  change (readOutput q).Perm ((readOutput s.machine).filter fun e => e.id ≠ id) at hDelete
  refine ⟨hpc', ?_, hwork, houts⟩
  change (readOutput s'.machine).Perm s'.G
  change s'.G = s.G at hG
  rw [hread, hG, hGraph]
  exact hDelete.trans (hOld.filter _)

private theorem yield_code : exactStorageOnlineProgram[exactStorageYieldAddress]? = some .yield := rfl

private def exactYieldHistory (s : InteractionState) : History :=
  let H := readOutput s.machine
  (s.history.1 ++ [s.work + 1, H.length] ++ H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ H.map Edge.weight, s.history.2.2)

theorem deliver_decremental_eq_some {n m b : ℕ} {G G' : Graph} {msg : EncodedUpdate}
    (h : deliver n m b true G msg = some G') :
    ∃ id, msg = ([1, id], []) ∧ (∃ e ∈ G, e.id = id) ∧
      G' = G.filter (fun e => e.id ≠ id) := by
  unfold deliver at h
  split at h
  · simp at h
  · rename_i id
    split at h
    · rename_i he
      exact ⟨id, rfl, he, (Option.some.inj h).symm⟩
    · contradiction
  · contradiction

theorem exactStorage_yield_continues (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (base : ℕ) (s : InteractionState) (h : ExactStorageReady base s)
    (hvalid : ValidGraph n s.G) :
    let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
    let yielded := step s
    yielded.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
    (yielded.done = true ∨
      let ready := step^[26] yielded
      ExactStorageReady base ready ∧ ready.G.Sublist s.G ∧
        ready.work = s.work + 27 ∧ ready.outputs = yielded.outputs) := by
  let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
  let y := step s
  change y.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
    (y.done = true ∨ let r := step^[26] y
      ExactStorageReady base r ∧ r.G.Sublist s.G ∧ r.work = s.work + 27 ∧ r.outputs = y.outputs)
  refine ⟨exactStorage_yield_outputs n m T η G S ω s h.pc h.notDone h.notHalted, ?_⟩
  let H := readOutput s.machine
  let hist := exactYieldHistory s
  let msg := S hist
  let outs := s.outputs ++ [⟨s.G, H, s.work+1⟩]
  by_cases hT : T ≤ s.outputs.length
  · left
    simp [y, step, onlineStep, h.pc, h.notHalted, h.notDone, yield_code, hT, outs, H]
  · cases hd : deliver n m 0 true s.G msg with
    | none =>
      left
      simp [msg, hist, exactYieldHistory, H, List.append_assoc] at hd
      simp [y, step, onlineStep, h.pc, h.notHalted, h.notDone, yield_code, hT, hd,
        msg, hist, exactYieldHistory, outs, H, List.append_assoc]
    | some G' =>
      right
      obtain ⟨id, hmsg, ⟨f, hf, hfid⟩, hG'⟩ := deliver_decremental_eq_some hd
      have hy : y =
          {s with
            machine := {s.machine with pc := exactStorageYieldAddress + 1}
            G := G'
            message := msg
            outputs := outs
            work := s.work + 1
            history := (hist.1 ++ msg.1, hist.2.1 ++ msg.2, hist.2.2)} := by
        simp [msg, hist, exactYieldHistory, H, List.append_assoc] at hd
        simp [y, step, onlineStep, h.pc, h.notHalted, h.notDone, yield_code, hT, hd,
          msg, hist, exactYieldHistory, outs, H, List.append_assoc]
      have hfH : f ∈ H := h.packed.mem_iff.mpr hf
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hfH
      obtain ⟨hj', hjf⟩ := List.getElem?_eq_some_iff.mp hj
      have hlen : H.length = s.machine.nm 0 := by simp [H, readOutput]
      have hj0 : j < s.machine.nm 0 := by rwa [hlen] at hj'
      have hid : (H[j]?).map Edge.id = some id := by simp [hj, hfid]
      have hidcell : s.machine.nm (3*j+1) = id := by
        have hh := hid
        change ((readOutput s.machine)[j]?).map Edge.id = some id at hh
        simpa [readOutput, hj0] using hh
      have hpos := h.indices j hj0
      rw [hidcell] at hpos
      have hyPc : y.machine.pc = exactStorageYieldAddress+1 := by rw [hy]
      have hy0 : y.machine.nr 0 = 0 := by rw [hy]; exact h.rzero
      have hy1 : y.machine.nr 1 = 1 := by rw [hy]; exact h.rone
      have hy2 : y.machine.nr 2 = base := by rw [hy]; exact h.rbase
      have hyMsg : y.message = ([1,id],[]) := by rw [hy]; exact hmsg
      have hyDone : y.done = false := by rw [hy]; exact h.notDone
      have hyHalt : y.machine.halted = false := by rw [hy]; exact h.notHalted
      have hynm : y.machine.nm = s.machine.nm := by rw [hy]
      have hyrm : y.machine.rm = s.machine.rm := by rw [hy]
      have hyG : y.G = s.G.filter (fun e => e.id ≠ id) := by rw [hy]; exact hG'
      have hyRead : readOutput y.machine = H := by simp [readOutput, H, hynm, hyrm]
      have hySep : 3 * y.machine.nm 0 < base := by rw [hynm]; exact h.separate
      have hyPos : y.machine.nm (base+id) = j+1 := by rwa [hynm]
      have hyJ : j < y.machine.nm 0 := by rwa [hynm]
      have hyId : ((readOutput y.machine)[j]?).map Edge.id = some id := by rwa [hyRead]
      have hyW : ∀ i < y.machine.nm 0, y.machine.rm i = 1 := by rw [hynm, hyrm]; exact h.weights
      have hyPerm : (readOutput y.machine).Perm s.G := by rw [hyRead]; exact h.packed
      let r := step^[26] y
      have hR := exactStorageUpdateBlock_correct n m T η G S ω y base id hyPc hy0 hy1 hy2 hyMsg hyDone hyHalt
      have hperm := exactStorage_update_refinement n m T η G s.G S ω y base id j
        hyPc hy0 hy1 hy2 hyMsg hyDone hyHalt hySep hyPos hyJ hyId hyW hyPerm hvalid hyG
      obtain ⟨hrpc, hrnm, hrrm, hr0, hr1, hr2, hrhalt, hrdone, hrwork, hrG, hrouts, _⟩ := hR
      change r.machine.nm = _ at hrnm
      change r.machine.rm = _ at hrrm
      have hrG' : r.G = _ := hrG
      rw [hyG] at hrG'
      have hsepR : 3 * r.machine.nm 0 < base := by
        rw [hrnm, exactDeleteMemory_count, hynm]
        have := h.separate
        omega
      have hW : ∀ i < r.machine.nm 0, r.machine.rm i = 1 := by
        rw [hrnm, hrrm, exactDeleteMemory_count, hynm, hyrm]
        exact fun i hi => h.weights i (by omega)
      have hDict : ∀ i < r.machine.nm 0,
          r.machine.nm (base + r.machine.nm (3*i+1)) = i + 1 := by
        rw [hrnm,hynm]
        exact exactDeleteMemory_preserves_index s.machine.nm base id j h.separate hpos hj0 h.indices
      refine ⟨⟨hrpc, hr0, hr1, hr2, hrdone, hrhalt, hsepR, hperm.2.1, hW, hDict⟩,
        ?_, ?_, hrouts⟩
      · rw [hrG']
        exact List.filter_sublist
      · change r.work = y.work + 26 at hrwork
        rw [hrwork, hy]

theorem exactStorage_done_on_last_yield (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (ω : ℕ → ℝ) (base : ℕ) (s : InteractionState) (h : ExactStorageReady base s)
    (hT : T ≤ s.outputs.length) :
    (onlineStep exactStorageOnlineProgram n m 0 T η G true S ω s).done = true := by
  simp [onlineStep, h.pc, h.notDone, h.notHalted, yield_code, hT]

private theorem exactTimed_append {G : Graph} {first : ℕ} {outs : List Snapshot} {o : Snapshot}
    (hs : ExactTimedOutputs G first outs)
    (ho : o.G.Sublist G ∧ o.H.Perm o.G ∧ o.work = first+27*outs.length) :
    ExactTimedOutputs G first (outs++[o]) := by
  intro j t hj
  by_cases h : j < outs.length
  · rw [List.getElem?_append_left h] at hj; exact hs _ _ hj
  · rw [List.getElem?_append_right (by omega)] at hj
    have hlen := List.getElem?_eq_some_iff.mp hj
    have hzero : j-outs.length = 0 := by have := hlen.1; simp at this; omega
    have hidx : j = outs.length := by omega
    rw [hzero] at hj
    have hot : o = t := by simpa using hj
    simpa [hidx,←hot] using ho

end ExactStorageProofs

open ExactStorageProofs

theorem solution (n m T base : ℕ) (η : ℝ) (G : Graph)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (hready : ExactStorageReady base s)
    (hg : ValidGraph n G) (hlive : s.G = G) (hout : s.outputs = []) :
    let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
    ∃ k ≤ 27*T+1, (step^[k] s).done = true ∧ (step^[k] s).machine.halted = false ∧
      (step^[k] s).outputs ≠ [] ∧ ExactTimedOutputs G (s.work+1) (step^[k] s).outputs := by
  let step := onlineStep exactStorageOnlineProgram n m 0 T η G true S ω
  let first := s.work+1
  have loop (r : ℕ) (v : InteractionState) (hr : ExactStorageReady base v)
      (hl : v.G.Sublist G) (hw : v.work+1 = first+27*v.outputs.length)
      (hlen : v.outputs.length+r = T) (hist : ExactTimedOutputs G first v.outputs) :
      ∃ k ≤ 27*r+1, (step^[k] v).done = true ∧ (step^[k] v).machine.halted = false ∧
        (step^[k] v).outputs ≠ [] ∧ ExactTimedOutputs G first (step^[k] v).outputs := by
    induction r generalizing v
    all_goals
      have hv : ValidGraph n v.G := ⟨(hl.map Edge.id).nodup hg.1,fun e he => hg.2 e (hl.subset he)⟩
      have hy := exactStorage_yield_continues n m T η G S ω base v hr hv
      change (step v).outputs = _ ∧ _ at hy
      have keep := exactTimed_append hist (o := ⟨v.G,readOutput v.machine,v.work+1⟩) ⟨hl,hr.packed,hw⟩
      rw [←hy.1] at keep
      have hhh : (step v).machine.halted = false := by
        have code : exactStorageOnlineProgram[v.machine.pc]? = some .yield := by rw [hr.pc]; rfl
        simp [step,onlineStep,code,hr.notDone,hr.notHalted]
        split <;> try rfl
        split <;> rfl
      have stop (hdone : (step v).done = true) : (step v).outputs ≠ [] := by rw [hy.1]; simp
    case zero =>
      have hd := exactStorage_done_on_last_yield n m T η G S ω base v hr (by omega)
      exact ⟨1,by omega,hd,hhh,stop hd,keep⟩
    case succ r ih =>
      rcases hy.2 with hd | ⟨hr',hl',hw',ho'⟩
      · exact ⟨1,by omega,hd,hhh,stop hd,keep⟩
      · let y := step^[26] (step v)
        change y.outputs = (step v).outputs at ho'
        have hlen' : y.outputs.length = v.outputs.length+1 := by rw [ho',hy.1]; simp
        change y.work = v.work+27 at hw'
        obtain ⟨k,hk,hd,hh,pos,hist'⟩ := ih y hr' (hl'.trans hl) (by omega) (by omega) (ho' ▸ keep)
        refine ⟨k+27,by omega,?_⟩
        rw [Function.iterate_add_apply]
        have he : step^[27] v = y := by
          change step^[26+1] v = _; rw [Function.iterate_succ_apply]
        rw [he]
        exact ⟨hd,hh,pos,hist'⟩
  exact loop T s hready (hlive ▸ List.Sublist.refl _) (by simp [first,hout])
    (by simp [hout]) (fun j o hj => by simp [hout] at hj)
