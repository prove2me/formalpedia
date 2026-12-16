-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_child_input_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T23:36:40.912582+00:00
-- url     : https://prove2.me/submissions/59901a75-c9cf-4615-add9-e712f9a21354

import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs
import Theorems.hex_31.hex_64.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_compiler_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_06.hex_80.Thm_AdaptiveRefresh_Main_Reduction_child_memory_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private readChildArray from Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs

namespace AdaptiveRefresh.Main.Reduction

private theorem inputProof_compiledSchedulerChild_layout : (∀ (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc : ℕ} {op : OnlineInstruction} (fetch : child[pc]? = some op),
    let entry := schedulerChildEntry leading.length child
    ∃ left right : OnlineProgram, left.length = entry pc ∧
      compiledSchedulerChild leading coord child trailing = left ++ schedulerChildOp entry coord pc op ++ right) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.2.1

private theorem inputProof_schedulerChildEntry_next : (∀ (start : ℕ) (child : OnlineProgram) {pc coord : ℕ}
    {op : OnlineInstruction} (fetch : child[pc]? = some op),
    let entry := schedulerChildEntry start child
    entry (pc+1) = entry pc + (schedulerChildOp entry coord pc op).length) :=
  scheduler_child_compiler_specifications.2.2.2.2.2.1

private theorem inputProof_embeddedVirtualRead_simulates : (∀ (leading trailing : OnlineProgram) (field : Bool)
    (base len dst address pc : ℕ) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = leading.length) (hh : s.machine.halted = false) (hd : s.done = false),
    let i := s.machine.nr (childReg address)
    let inside := i < s.machine.nr len
    let cost := if inside then 4 else 2
    let u := (onlineStep (leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing)
      n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = leading.length+5 ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then
        {q with
          rr := Function.update q.rr dst (if inside then s.machine.rm (s.machine.nr base+i) else 0)}
      else
        {q with
          nr := Function.update q.nr dst (if inside then s.machine.nm (s.machine.nr base+i) else 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j)) :=
  child_compiler_specifications.2.2.2.1

private theorem inputProof_virtualReadCode_relocate : (∀ (field : Bool) (start base len dst address : ℕ),
    (virtualReadCode field 0 base len dst address).map (relocateBranch start) =
      virtualReadCode field start base len dst address) :=
  child_compiler_specifications.2.2.1

private theorem inputProof_virtualReadCode_correct : (∀ (realField : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let i := s.nr (childReg address)
    let inside := i < s.nr len
    let f := (arithmeticStep (virtualReadCode realField 0 base len dst address))^[if inside then 4 else 2] s
    f.pc = 5 ∧ f.halted = false ∧ f.nm = s.nm ∧ f.rm = s.rm ∧
      (if realField then f.rr (childReg dst) = (if inside then s.rm (s.nr base + i) else 0)
       else f.nr (childReg dst) = (if inside then s.nm (s.nr base + i) else 0))) :=
  child_compiler_specifications.1

private theorem ChildRunFrame.inputProof_of_unchanged_banks : (∀ {s t : ArithmeticState}
    (ctrl : ∀ j, (j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ 37 ≤ j ∧ j ≤ 38 ∨ j = 40 ∨ j = 41 ∨ 56 ≤ j ∧ j < 64) →
      t.nr j = s.nr j)
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    ChildRunFrame s t) :=
  child_memory_specifications.2.2.2.2.2.2.2.1

private theorem inputProof_schedulerEmbeddedCore_pc_interval : (∀ (pre post : OnlineProgram) (block : List ArithmeticInstruction)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (ticks : ℕ) (pc : s.machine.pc = pre.length) (running : s.done = false)
    (live : ((arithmeticStep block)^[ticks] {s.machine with pc := 0}).halted = false)
    (i : ℕ) (inside : i < ticks),
    let q := (onlineStep (embedCoreBlock pre block post) n m b T ε G dec S ω)^[i] s
    pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+block.length) :=
  child_memory_specifications.1

private theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

private def inputEdgeField (n m : ℕ) (G : Graph) (i field : ℕ) : ℕ :=
  ((initialNatInput n m G)[exactOutputHead i + 2 + field]?).getD 0

private theorem edge_field_cells (G : Graph) (i : ℕ) :
    let cells := G.flatMap (fun e => [e.id, e.u, e.v])
    cells[3*i]? = G[i]?.map Edge.id ∧
      cells[3*i+1]? = G[i]?.map Edge.u ∧
      cells[3*i+2]? = G[i]?.map Edge.v := by
  induction G generalizing i with
  | nil => simp
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h0 : 3*(i+1) = (3*i).succ.succ.succ := by omega
      have h1 : 3*(i+1)+1 = (3*i+1).succ.succ.succ := by omega
      have h2 : 3*(i+1)+2 = (3*i+2).succ.succ.succ := by omega
      simpa [h0,h1,h2] using ih i

private theorem exactInputEdgeFields (n m : ℕ) (G : Graph) (i : Fin G.length) :
    inputEdgeField n m G i.val 0 = G[i].id ∧
    inputEdgeField n m G i.val 1 = G[i].u ∧
    inputEdgeField n m G i.val 2 = G[i].v := by
  obtain ⟨h0,h1,h2⟩ := edge_field_cells G i.val
  have ha₀ : exactOutputHead i.val + 2 + 0 = (3*i.val).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₁ : exactOutputHead i.val + 2 + 1 = (3*i.val+1).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₂ : exactOutputHead i.val + 2 + 2 = (3*i.val+2).succ.succ.succ := by simp [exactOutputHead_eq]
  simp [inputEdgeField, initialNatInput, ha₀, ha₁, ha₂, h0,h1,h2,
    List.getElem?_eq_getElem i.isLt]

private theorem weighted_input_fields (n m : ℕ) (ε : ℝ) (G : Graph) (i : Fin G.length) :
    let ns := initialNatInput n m G
    let rs := initialRealInput ε G
    ns[3*i.val+3]?.getD 0 = G[i].id ∧ ns[3*i.val+4]?.getD 0 = G[i].u ∧
    ns[3*i.val+5]?.getD 0 = G[i].v ∧ rs[i.val+1]?.getD 0 = G[i].weight := by
  obtain ⟨hid,hu,hv⟩ := exactInputEdgeFields n m G i
  simp only [inputEdgeField, exactOutputHead_eq] at hid hu hv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, Nat.add_assoc] using hid
  · simpa only [Nat.add_assoc] using hu
  · simpa only [Nat.add_assoc] using hv
  · simp [initialRealInput]

private theorem weighted_initialNatInput_length (n m : ℕ) (G : Graph) :
    (initialNatInput n m G).length = 3*G.length+3 := by
  have fields : (G.flatMap (fun e => [e.id,e.u,e.v])).length = 3*G.length := by
    induction G with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp [initialNatInput, fields]

/-- The actual input arrays agree with the initial encoding used by the child. -/
private def VirtualInitialBuffer (s : ArithmeticState) (n m : ℕ) (δ : ℝ) (G : Graph) : Prop :=
  s.nr 21 = (initialNatInput n m G).length ∧ s.nr 22 = (initialRealInput δ G).length ∧
  (∀ i < s.nr 21, s.nm (s.nr 17+i) = (initialNatInput n m G)[i]?.getD 0) ∧
  (∀ i < s.nr 22, s.rm (s.nr 18+i) = (initialRealInput δ G)[i]?.getD 0)

private theorem virtualInitialBuffer_of_rows (s : ArithmeticState) (n m : ℕ) (δ : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hδ : s.rm (s.nr 18) = δ)
    (hrow : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧
      s.rm (s.nr 18+(j.val+1)) = G[j].weight) :
    VirtualInitialBuffer s n m δ G := by
  refine ⟨hnLen.trans (weighted_initialNatInput_length n m G).symm, ?_, ?_, ?_⟩
  · simpa [initialRealInput, Nat.add_comm] using hrLen
  · intro i hi
    rw [hnLen] at hi
    by_cases hsmall : i < 3
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp [initialNatInput,hn,hm,hg]
    · let j : Fin G.length := ⟨(i-3)/3, by omega⟩
      obtain ⟨nid,nu,nv,rw⟩ := weighted_input_fields n m δ G j
      obtain ⟨mid,mu,mv,mw⟩ := hrow j
      have hc : i = 3*j.val+3 ∨ i = 3*j.val+4 ∨ i = 3*j.val+5 := by
        change i = 3*((i-3)/3)+3 ∨ i = 3*((i-3)/3)+4 ∨ i = 3*((i-3)/3)+5
        omega
      rcases hc with he | he | he
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mid.trans (nid.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mu.trans (nu.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mv.trans (nv.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
  · intro i hi
    rw [hrLen] at hi
    by_cases hzero : i = 0
    · subst i
      simpa [initialRealInput] using hδ
    · let j : Fin G.length := ⟨i-1, by omega⟩
      have he : i = j.val+1 := by change i = i-1+1; omega
      exact (congrArg (fun a => s.rm (s.nr 18+a)) he).trans
        ((hrow j).2.2.2.trans ((weighted_input_fields n m δ G j).2.2.2.symm.trans
          (congrArg (fun a => (initialRealInput δ G)[a]?.getD 0) he.symm)))

theorem compiledSchedulerChild_read (leading trailing child : OnlineProgram) (coord pc dst addr : ℕ)
    (update bank : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr)) (hd : s.done = false)
    (hl : s.machine.halted = false) (hp : s.machine.pc = schedulerChildEntry leading.length child pc) :
    let base := childInputBase update bank
    let cost := if s.machine.nr (childReg addr) < s.machine.nr (base+4) then 4 else 2
    let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[cost] s
    t.machine.pc = schedulerChildEntry leading.length child (pc+1) ∧
      t = {s with machine := t.machine, work := s.work+cost} ∧
      activeChildState t.machine (pc+1) = readChildArray s.machine (pc+1) update bank dst addr ∧
      ChildRunFrame s.machine t.machine ∧ t.machine.nr 40 = s.machine.nr 40 ∧
      (∀ i < cost, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (pc+1)) := by
  let entry := schedulerChildEntry leading.length child
  let base := childInputBase update bank
  let cost := if s.machine.nr (childReg addr) < s.machine.nr (base+4) then 4 else 2
  let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[cost] s
  obtain ⟨left,right,size,layout⟩ := inputProof_compiledSchedulerChild_layout leading trailing child coord fetch
  have eq : compiledSchedulerChild leading coord child trailing =
      left ++ (virtualReadCode bank left.length base (base+4) dst addr).map .core ++ right := by
    rw [layout,size]
    cases update <;> cases bank <;> rfl
  have step := inputProof_embeddedVirtualRead_simulates left right bank base (base+4) dst addr pc n m b T ε G
    dec S ω s (hp.trans size.symm) hl hd
  dsimp only at step
  rw [← eq] at step
  obtain ⟨pos,w,nat,real,hist,g,msg,outs,done,virt,reg,_⟩ := step
  change t.machine.pc = _ at pos
  have next := inputProof_schedulerChildEntry_next leading.length child (coord := coord) fetch
  have width : (schedulerChildOp entry coord pc (childInputOp update bank dst addr)).length = 5 := by
    cases update <;> cases bank <;> rfl
  change entry (pc+1) = entry pc + _ at next
  rw [width] at next
  refine ⟨pos.trans ((congrArg (·+5) size).trans next.symm),?_,?_,?_,reg 40 (by decide) (by decide),?_⟩
  · change t = {s with machine := t.machine, work := s.work+cost}
    change InteractionState.mk t.machine t.G t.message t.history t.outputs t.work t.done = _
    exact congrArg (fun q : InteractionState => q) (by
      congr 1
      all_goals first | exact g | exact msg | exact hist | exact outs | exact w | exact done.trans hd.symm)
  · change activeChildState t.machine (pc+1) = _
    change t.machine.nm = _ at nat
    change t.machine.rm = _ at real
    change virtualState t.machine (pc+1) = _ at virt
    have h1 : t.machine.nr 1 = s.machine.nr 1 := reg 1 (by decide) (by decide)
    have h2 : t.machine.nr 2 = s.machine.nr 2 := reg 2 (by decide) (by decide)
    have h56 : t.machine.nr 56 = s.machine.nr 56 := reg 56 (by decide) (by decide)
    unfold activeChildState readChildArray
    rw [virt,nat,real,h1,h2,h56]
    cases bank <;> rfl
  · exact ChildRunFrame.inputProof_of_unchanged_banks (fun j hj => reg j (by omega) (by omega)) nat real
  · let block := virtualReadCode bank 0 base (base+4) dst addr
    have embedded : embedCoreBlock left block right = compiledSchedulerChild leading coord child trailing := by
      rw [eq]
      unfold embedCoreBlock block
      rw [← inputProof_virtualReadCode_relocate bank left.length base (base+4) dst addr, List.map_map]
      rfl
    have live := (inputProof_virtualReadCode_correct bank base (base+4) dst addr {s.machine with pc := 0} rfl hl).2.1
    intro i hi
    have bounded := inputProof_schedulerEmbeddedCore_pc_interval left right block n m b T ε G dec S ω s cost
      (hp.trans size.symm) hd live i hi
    rw [embedded,size] at bounded
    change entry pc ≤ _ ∧ _ < entry (pc+1)
    rw [next]
    simpa [block,virtualReadCode] using bounded

theorem ChildArray.read {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values) (i : ℕ) (zero : α) :
    (if i < len then mem (base+i) else zero) = values[i]?.getD zero := by
  rw [a.length_eq]
  by_cases hi : i < values.length
  · simp [hi,a.cells i hi]
  · simp [hi,List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem ChildArray.ofFn_eq {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values) :
    List.ofFn (fun i : Fin len => mem (base+i.val)) = values := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using a.length_eq
  · intro i _ hi
    simpa only [List.getElem_ofFn] using a.cells i hi

theorem ChildInputArrays.preserve_cells {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → t.nm i = s.nm i)
    (real : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → t.rm i = s.rm i) :
    ChildInputArrays t n m η G msg := by
  have keep {α : Type} {old new : ℕ → α} {j : ℕ} {xs : List α}
      (hj : 17 ≤ j ∧ j ≤ 20) (cells : ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → new i = old i)
      (ok : ChildArray old (s.nr j) (s.nr (j+4)) xs) :
      ChildArray new (t.nr j) (t.nr (j+4)) xs := by
    rw [base j (by omega),base (j+4) (by omega)]
    refine ⟨ok.length_eq,fun i hi => ?_⟩
    rw [cells _ (by omega) (by rw [ok.length_eq]; omega)]
    exact ok.cells i hi
  refine ⟨keep (j := 17) (by decide) (nat 17 (by decide) (by decide)) a.initN,
    keep (j := 18) (by decide) (real 18 (by decide) (by decide)) a.initR,
    keep (j := 19) (by decide) (nat 19 (by decide) (by decide)) a.updateN,
    keep (j := 20) (by decide) (real 20 (by decide) (by decide)) a.updateR,?_⟩
  intro j lo hi
  rw [base j (by omega),base (j+4) (by omega),bound]
  exact a.reserved j lo hi

theorem ChildInputArrays.preserve_ranges {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr 56 → t.nm i = s.nm i)
    (real : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr 56 → t.rm i = s.rm i) :
    ChildInputArrays t n m η G msg :=
  a.preserve_cells base bound
    (fun j lo hi i start bound => nat j lo hi i start (bound.trans_le (a.reserved j lo hi)))
    (fun j lo hi i start bound => real j lo hi i start (bound.trans_le (a.reserved j lo hi)))

theorem ChildInputArrays.preserve_input {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ i < s.nr 56, t.nm i = s.nm i) (real : ∀ i < s.nr 56, t.rm i = s.rm i) :
    ChildInputArrays t n m η G msg :=
  a.preserve_ranges base bound (fun _ _ _ i _ hi => nat i hi) (fun _ _ _ i _ hi => real i hi)

theorem ChildInputArrays.preserve {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg) (f : ChildRunFrame s t) :
    ChildInputArrays t n m η G msg :=
  a.preserve_input (fun j h => f.control j (by omega)) (f.control 56 (by simp)) f.natCell f.realCell

theorem compiledSchedulerChild_input_step (leading trailing child : OnlineProgram)
    (coord pc dst addr : ℕ) (update bank : Bool)
    (n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr))
    (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc)
    (alive : ch.done = false) (mach : ch.machine = activeChildState s.machine pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message) :
    ∃ ticks ≤ 4,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      t = {s with machine := t.machine, work := s.work+ticks} ∧
      t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.machine.nr 40 = s.machine.nr 40 ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (pc+1)) := by
  let i := s.machine.nr (childReg addr)
  let ticks := if i < s.machine.nr (childInputBase update bank+4) then 4 else 2
  obtain ⟨pos,pres,sim,frame,cursor,window⟩ := compiledSchedulerChild_read leading trailing child coord pc dst addr update bank
    n m b T ε G dec S ω s fetch hd hl hp
  refine ⟨ticks,by dsimp [ticks]; split <;> decide,pres,?_⟩
  have srcpc : ch.machine.pc = pc := by rw [mach]; rfl
  have srclive : ch.machine.halted = false := by rw [mach]; exact hl
  have srcaddr : ch.machine.nr addr = i := by rw [mach]; rfl
  cases update <;> cases bank <;>
    simp only [onlineStep,alive,srclive,Bool.false_eq_true,or_self,if_false,srcpc,fetch,childInputOp]
  all_goals
    refine ⟨pos,sim.trans ?_,frame,cursor,window⟩
    simp only [readChildArray,childInputBase,Bool.false_eq_true,if_false,if_true,Nat.reduceAdd,
      srcaddr,i,inputs.initN.read (s.machine.nr (childReg addr)) 0,inputs.initR.read (s.machine.nr (childReg addr)) 0,
      inputs.updateN.read (s.machine.nr (childReg addr)) 0,inputs.updateR.read (s.machine.nr (childReg addr)) 0,
      mach,activeChildState,virtualState,hl]

theorem appendChildEdge_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep appendChildEdgeCode)^[9] s
    let a := s.nr 25
    let b := s.nr 26
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = a+3 ∧ t.nr 26 = b+1 ∧
      t.nm = Function.update (Function.update (Function.update s.nm a (s.nr 13)) (a+1) (s.nr 14))
        (a+2) (s.nr 15) ∧ t.rm = Function.update s.rm b (s.rr 14) ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 25 → j ≠ 26 → t.nr j = s.nr j) := by
  simp [appendChildEdgeCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,Nat.add_assoc]
  intro j h₈ h₂₅ h₂₆
  simp [Function.update_apply,h₈,h₂₅,h₂₆]

/-- The completed birth record can be passed directly to the checkpoint
simulator. Its update arrays are empty until the first deletion. -/
theorem childBirthArrays (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hη : s.rm (s.nr 18) = η)
    (rows : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧ s.rm (s.nr 18+(j.val+1)) = G[j].weight)
    (emptyN : s.nr 23 = 0) (emptyR : s.nr 24 = 0)
    (space : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56) :
    ChildInputArrays s n m η G ([],[]) := by
  obtain ⟨nl,rl,ncells,rcells⟩ := virtualInitialBuffer_of_rows s n m η G hnLen hrLen hn hm hg hη rows
  refine ⟨⟨nl,?_⟩,⟨rl,?_⟩,⟨emptyN,?_⟩,⟨emptyR,?_⟩,space⟩
  · intro i hi
    simpa [List.getElem?_eq_getElem hi] using ncells i (nl.symm ▸ hi)
  · intro i hi
    simpa [List.getElem?_eq_getElem hi] using rcells i (rl.symm ▸ hi)
  all_goals intro i hi; simp at hi

theorem projectCachedRow_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (parents : List ℕ) (a : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (hu : s.nr 14 < parents.length) (hv : s.nr 15 < parents.length) :
    let t := (arithmeticStep projectCachedRowCode)^[6] s
    let u := parents[s.nr 14]
    let v := parents[s.nr 15]
    cachedRow t = {cachedRow s with u := u,v := v} ∧ t.pc = 6 ∧ t.halted = false ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → t.nr j = s.nr j) := by
  simp [projectCachedRowCode,cachedRow,arithmeticStep,Function.iterate_succ_apply',hp,hl,
    a.cells _ hu,a.cells _ hv]
  intro j p q r h
  simp [p,q,r,h]


private theorem copyBirthFields_loop (s : ArithmeticState) (count : ℕ)
    (hp : s.pc = 2) (hl : s.halted = false) (remaining : s.nr 30 = count)
    (hz : s.nr 8 = 0) (ho : s.nr 9 = 1) (sep : s.nr 25+count ≤ s.nr 28) :
    let t := (arithmeticStep copyBirthFieldsCode)^[7*count+1] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = s.nr 25+count ∧
      t.nr 28 = s.nr 28+s.nr 29*count ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 13 → j ≠ 25 → j ≠ 28 → j ≠ 30 → t.nr j = s.nr j) ∧
      ∀ i, t.nm i = if s.nr 25 ≤ i ∧ i < s.nr 25+count
        then s.nm (s.nr 28+s.nr 29*(i-s.nr 25)) else s.nm i := by
  let f := arithmeticStep copyBirthFieldsCode
  induction count generalizing s with
  | zero =>
    simp [f,copyBirthFieldsCode,arithmeticStep,hp,hl,remaining,hz,
      show ∀ i, ¬(s.nr 25 ≤ i ∧ i < s.nr 25) from fun i => by omega]
  | succ k ih =>
    let u : ArithmeticState := {s with
      pc := 2
      nr := Function.update (Function.update (Function.update (Function.update s.nr
        13 (s.nm (s.nr 28))) 28 (s.nr 28+s.nr 29)) 25 (s.nr 25+1)) 30 k
      nm := Function.update s.nm (s.nr 25) (s.nm (s.nr 28))}
    have steps : f^[7] s = u := by
      simp [f,u,copyBirthFieldsCode,arithmeticStep,Function.iterate_succ_apply',hp,hl,remaining,hz,ho]
    have sep' : u.nr 25+k ≤ u.nr 28 := by simp [u]; omega
    obtain ⟨pos,live,dst,src,rm,rr,regs,mem⟩ := ih u rfl hl (by simp [u])
      (by simpa [u] using hz) (by simpa [u] using ho) sep'
    dsimp only
    rw [show 7*(k+1)+1 = (7*k+1)+7 by omega,Function.iterate_add_apply,
      show (arithmeticStep copyBirthFieldsCode)^[7] s = u from steps]
    refine ⟨pos,live,?_,?_,rm,rr,?_,?_⟩
    · simpa [u,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using dst
    · simpa [u,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using src
    · intro j h13 h25 h28 h30
      exact (regs j h13 h25 h28 h30).trans (by simp [u,h13,h25,h28,h30])
    · intro i
      rw [mem]
      by_cases start : i = s.nr 25
      · subst i
        simp [u]
      · have inside : s.nr 25+1 ≤ i ∧ i < s.nr 25+1+k ↔
            s.nr 25 ≤ i ∧ i < s.nr 25+(k+1) := by omega
        simp only [u,Function.update_of_ne (by decide : (25 : ℕ) ≠ 30),Function.update_self,
          Function.update_of_ne (by decide : (28 : ℕ) ≠ 30),Function.update_of_ne (by decide : (28 : ℕ) ≠ 25),
          Function.update_of_ne (by decide : (29 : ℕ) ≠ 30),Function.update_of_ne (by decide : (29 : ℕ) ≠ 25),
          Function.update_of_ne (by decide : (29 : ℕ) ≠ 28),Function.update_of_ne (by decide : (29 : ℕ) ≠ 13),
          inside,Function.update_of_ne start]
        by_cases h : s.nr 25 ≤ i ∧ i < s.nr 25+(k+1)
        · have idx : i-s.nr 25 = (i-(s.nr 25+1))+1 := by omega
          have read : s.nr 28+s.nr 29+s.nr 29*(i-(s.nr 25+1)) ≠ s.nr 25 := by omega
          rw [if_pos h,if_pos h,Function.update_of_ne read,idx,Nat.mul_succ]
          congr 1
          omega
        · rw [if_neg h,if_neg h]

theorem copyBirthFields_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (sep : s.nr 25+s.nr 30 ≤ s.nr 28) :
    let t := (arithmeticStep copyBirthFieldsCode)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = s.nr 25+s.nr 30 ∧
      t.nr 28 = s.nr 28+s.nr 29*s.nr 30 ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 13 → j ≠ 25 → j ≠ 28 → j ≠ 30 → t.nr j = s.nr j) ∧
      ∀ i, t.nm i = if s.nr 25 ≤ i ∧ i < s.nr 25+s.nr 30
        then s.nm (s.nr 28+s.nr 29*(i-s.nr 25)) else s.nm i := by
  let u : ArithmeticState := {s with pc := 2,nr := Function.update (Function.update s.nr 8 0) 9 1}
  have setup : (arithmeticStep copyBirthFieldsCode)^[2] s = u := by
    simp [u,copyBirthFieldsCode,arithmeticStep,Function.iterate_succ_apply',hp,hl]
  have loop := copyBirthFields_loop u (s.nr 30) rfl hl (by simp [u]) (by simp [u]) (by simp [u])
    (by simpa [u] using sep)
  dsimp only
  rw [show 7*s.nr 30+3 = (7*s.nr 30+1)+2 by omega,Function.iterate_add_apply,setup]
  obtain ⟨pos,live,dst,src,rm,rr,regs,mem⟩ := loop
  refine ⟨pos,live,by simpa [u] using dst,by simpa [u] using src,rm,rr,
    regs 8 (by decide) (by decide) (by decide) (by decide),
    regs 9 (by decide) (by decide) (by decide) (by decide),?_,by simpa [u] using mem⟩
  intro j h8 h9 h13 h25 h28 h30
  exact (regs j h13 h25 h28 h30).trans (by simp [u,h8,h9])

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (leading trailing child : OnlineProgram) (coord pc dst addr : ℕ)
    (update bank : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr)) (hd : s.done = false)
    (hl : s.machine.halted = false) (hp : s.machine.pc = schedulerChildEntry leading.length child pc),
    let base := childInputBase update bank
    let cost := if s.machine.nr (childReg addr) < s.machine.nr (base+4) then 4 else 2
    let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[cost] s
    t.machine.pc = schedulerChildEntry leading.length child (pc+1) ∧
      t = {s with machine := t.machine, work := s.work+cost} ∧
      activeChildState t.machine (pc+1) = readChildArray s.machine (pc+1) update bank dst addr ∧
      ChildRunFrame s.machine t.machine ∧ t.machine.nr 40 = s.machine.nr 40 ∧
      (∀ i < cost, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (pc+1))) ∧
  (∀ {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values) (i : ℕ) (zero : α),
    (if i < len then mem (base+i) else zero) = values[i]?.getD zero) ∧
  (∀ {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values),
    List.ofFn (fun i : Fin len => mem (base+i.val)) = values) ∧
  (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → t.nm i = s.nm i)
    (real : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr j + s.nr (j+4) → t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) ∧
  (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr 56 → t.nm i = s.nm i)
    (real : ∀ j, 17 ≤ j → j ≤ 20 → ∀ i, s.nr j ≤ i → i < s.nr 56 → t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) ∧
  (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg)
    (base : ∀ j, 17 ≤ j ∧ j ≤ 24 → t.nr j = s.nr j) (bound : t.nr 56 = s.nr 56)
    (nat : ∀ i < s.nr 56, t.nm i = s.nm i) (real : ∀ i < s.nr 56, t.rm i = s.rm i),
    ChildInputArrays t n m η G msg) ∧
  (∀ {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg) (f : ChildRunFrame s t),
    ChildInputArrays t n m η G msg) ∧
  (∀ (leading trailing child : OnlineProgram)
    (coord pc dst addr : ℕ) (update bank : Bool)
    (n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr))
    (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc)
    (alive : ch.done = false) (mach : ch.machine = activeChildState s.machine pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message),
    ∃ ticks ≤ 4,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      t = {s with machine := t.machine, work := s.work+ticks} ∧
      t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.machine.nr 40 = s.machine.nr 40 ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s
        schedulerChildEntry leading.length child pc ≤ q.machine.pc ∧
        q.machine.pc < schedulerChildEntry leading.length child (pc+1))) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let t := (arithmeticStep appendChildEdgeCode)^[9] s
    let a := s.nr 25
    let b := s.nr 26
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = a+3 ∧ t.nr 26 = b+1 ∧
      t.nm = Function.update (Function.update (Function.update s.nm a (s.nr 13)) (a+1) (s.nr 14))
        (a+2) (s.nr 15) ∧ t.rm = Function.update s.rm b (s.rr 14) ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 25 → j ≠ 26 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hη : s.rm (s.nr 18) = η)
    (rows : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧ s.rm (s.nr 18+(j.val+1)) = G[j].weight)
    (emptyN : s.nr 23 = 0) (emptyR : s.nr 24 = 0)
    (space : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56),
    ChildInputArrays s n m η G ([],[])) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (parents : List ℕ) (a : ChildArray s.nm (s.nr 19+4) parents.length parents)
    (hu : s.nr 14 < parents.length) (hv : s.nr 15 < parents.length),
    let t := (arithmeticStep projectCachedRowCode)^[6] s
    let u := parents[s.nr 14]
    let v := parents[s.nr 15]
    cachedRow t = {cachedRow s with u := u,v := v} ∧ t.pc = 6 ∧ t.halted = false ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 14 → j ≠ 15 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (sep : s.nr 25+s.nr 30 ≤ s.nr 28),
    let t := (arithmeticStep copyBirthFieldsCode)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 25 = s.nr 25+s.nr 30 ∧
      t.nr 28 = s.nr 28+s.nr 29*s.nr 30 ∧ t.rm = s.rm ∧ t.rr = s.rr ∧ t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 13 → j ≠ 25 → j ≠ 28 → j ≠ 30 → t.nr j = s.nr j) ∧
      ∀ i, t.nm i = if s.nr 25 ≤ i ∧ i < s.nr 25+s.nr 30
        then s.nm (s.nr 28+s.nr 29*(i-s.nr 25)) else s.nm i) :=
  ⟨@compiledSchedulerChild_read,
    @ChildArray.read,
    @ChildArray.ofFn_eq,
    @ChildInputArrays.preserve_cells,
    @ChildInputArrays.preserve_ranges,
    @ChildInputArrays.preserve_input,
    @ChildInputArrays.preserve,
    @compiledSchedulerChild_input_step,
    @appendChildEdge_correct,
    @childBirthArrays,
    @projectCachedRow_correct,
    @copyBirthFields_correct⟩

#print axioms solution
