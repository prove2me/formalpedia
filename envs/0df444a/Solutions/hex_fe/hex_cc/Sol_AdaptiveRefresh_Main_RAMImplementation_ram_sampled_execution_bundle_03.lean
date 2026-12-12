-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_03
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T23:15:31.598565+00:00
-- url     : https://prove2.me/submissions/eb799f2c-bb0f-4697-a062-783ea8d5f76e

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_27.hex_9e.Thm_AdaptiveRefresh_Main_RAMImplementation_gapKernel_correct_of_depth

import Theorems.hex_72.hex_62.Thm_AdaptiveRefresh_Main_RAMImplementation_heapUpdatePath_marks

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic

import Theorems.hex_d6.hex_a1.Thm_AdaptiveRefresh_Main_RAMImplementation_realToNat_outer_loop

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

local notation "natToRealKernel_correct" => (And.right AdaptiveRefresh.Main.RAMImplementation.ram_rate_arithmetic)

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private structure RankUpdateState (s : ArithmeticState) (base node : ℕ) (δ : ℝ) : Prop where
  pc : s.pc = 1
  base_reg : s.nr 70 = base
  node_reg : s.nr 71 = node
  zero_reg : s.nr 72 = 0
  delta_reg : s.rr 70 = δ
  running : s.halted = false

private theorem rank_update_step (s : ArithmeticState) (base node : ℕ) (δ : ℝ)
    (hs : RankUpdateState s base node δ) :
    let parent := s.nm (base + node)
    let a := (arithmeticStep rankUpdateKernel)^[6] s
    a.pc = (if parent ≤ 0 then 7 else 1) ∧ a.halted = false ∧
      a.nr 70 = base ∧ a.nr 71 = parent ∧ a.nr 72 = 0 ∧ a.rr 70 = δ ∧
      a.nm = s.nm ∧
      a.rm = Function.update s.rm (base+node) (s.rm (base+node)+δ) := by
  simp [Function.iterate_succ_apply', arithmeticStep, rankUpdateKernel, hs.pc, hs.running,
    hs.base_reg, hs.node_reg, hs.delta_reg, hs.zero_reg]

private theorem rank_update_path (s : ArithmeticState) (base node : ℕ) (δ : ℝ)
    (path : List ℕ) (hne : path ≠ []) (hs : RankUpdateState s base node δ)
    (hchain : RankParentChain s.nm base node path) :
    let a := (arithmeticStep rankUpdateKernel)^[6 * path.length] s
    a.pc = 7 ∧ a.halted = false ∧ a.nm = s.nm ∧ a.rm = addAlongRankPath s.rm base δ path := by
  induction path generalizing s node with
  | nil => exact (hne rfl).elim
  | cons x rest ih =>
    obtain ⟨rfl, hx, hc⟩ := hchain
    let a := (arithmeticStep rankUpdateKernel)^[6] s
    let parent := s.nm (base + node)
    obtain ⟨hpc, hh, hb, hp, hz, hd, hm, hw⟩ := rank_update_step s base node δ hs
    change a.pc = (if parent ≤ 0 then 7 else 1) at hpc
    cases rest with
    | nil =>
      have hzero : parent = 0 := hc
      refine ⟨?_, hh, hm, hw⟩
      change a.pc = 7
      rw [hzero] at hpc
      simpa only [le_refl, if_pos] using hpc
    | cons y rest =>
      have hp0 : 0 < parent := by
        obtain ⟨he, hy, _⟩ := hc
        change parent = y at he
        rwa [he]
      have ha : RankUpdateState a base parent δ :=
        ⟨by simpa only [if_neg hp0.not_ge] using hpc, hb, hp, hz, hd, hh⟩
      have hc' : RankParentChain a.nm base parent (y :: rest) := by rwa [hm]
      have hstep := ih a parent (by simp) ha hc'
      rw [show 6 * (node :: y :: rest).length = 6 * (y :: rest).length + 6 by
        simp; omega, Function.iterate_add_apply]
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1.trans hm, by
        rw [addAlongRankPath, ← hw]
        exact hstep.2.2.2⟩

private theorem rankUpdateKernel_correct (s : ArithmeticState) (base node : ℕ) (δ : ℝ)
    (path : List ℕ) (hne : path ≠ [])
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hb : s.nr 70 = base) (hn : s.nr 71 = node) (hd : s.rr 70 = δ)
    (hchain : RankParentChain s.nm base node path) :
    let a := (arithmeticStep rankUpdateKernel)^[6 * path.length + 1] s
    a.pc = 7 ∧ a.halted = false ∧ a.nm = s.nm ∧ a.rm = addAlongRankPath s.rm base δ path := by
  have hinit : arithmeticStep rankUpdateKernel s =
      {s with pc := 1, nr := Function.update s.nr 72 0} := by
    simp [arithmeticStep, rankUpdateKernel, hpc, hh]
  rw [Function.iterate_add_apply, Function.iterate_one, hinit]
  let a := {s with pc := 1, nr := Function.update s.nr 72 0}
  have ha : RankUpdateState a base node δ :=
    ⟨rfl, by simpa [a] using hb, by simpa [a] using hn, by simp [a], hd, hh⟩
  exact rank_update_path a base node δ path hne ha hchain

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem counterSummaryKernel_correct (s : ArithmeticState)
    (hpc : s.pc = 0) (hhalt : s.halted = false) :
    let l := s.nr 80
    let r := s.nr 81
    let p := s.nr 82
    let ans := (arithmeticStep counterSummaryKernel)^[7] s
    ans.pc = 11 ∧ ans.halted = false ∧
      ans.rm = Function.update s.rm p (max (s.rm l) (s.rm r)) ∧
      ans.nm = Function.update s.nm p (s.nm (if s.rm r ≤ s.rm l then l else r)) := by
  classical
  by_cases h : s.rm (s.nr 81) ≤ s.rm (s.nr 80)
  · simp [Function.iterate_succ_apply', arithmeticStep, counterSummaryKernel, hpc, hhalt,
      h, max_eq_left h]
  · simp [Function.iterate_succ_apply', arithmeticStep, counterSummaryKernel, hpc, hhalt,
      h, max_eq_right (le_of_lt (lt_of_not_ge h))]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- One exact geometric skip uses at most 9 + 18 times the number of bits in
the block length, including setup, table writes, all comparisons, and exit. -/
private theorem gapKernel_correct (s : ArithmeticState) (length base : ℕ) (q u : ℝ)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (hl : s.nr 40 = length) (hb : s.nr 41 = base) (hq' : s.rr 40 = q) (hu' : s.rr 41 = u)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    ∃ t ≤ 9 + 18 * (length.log2 + 1), let a := (arithmeticStep gapKernel)^[t] s
      GapInputs a length base q u ∧ a.pc = 25 ∧ a.nr 42 = geometricGap q u length ∧
        GapFrame base a s := by
  by_cases hzero : length = 0
  · rw [hzero] at hl ⊢
    obtain ⟨t,ht,ha⟩ := gapKernel_correct_of_depth s 0 base 0 q u hpc hh hl hb hq' hu'
      (fun _ h => (Nat.not_lt_zero _ h).elim) (by decide) hq hu
    exact ⟨t, by omega, ha⟩
  · exact gapKernel_correct_of_depth s length base (length.log2 + 1) q u hpc hh hl hb hq' hu'
      (fun i hi => (Nat.le_log2 hzero).mp (Nat.le_of_lt_succ hi)) (Nat.lt_log2_self) hq hu

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Child subtrees occupy adjacent, disjoint ranges of leaf addresses. -/
private theorem activeTreeLeaves_range (alive : ℕ → Bool) (depth node k : ℕ)
    (hk : k ∈ activeTreeLeaves alive depth node) :
    2^depth * node ≤ k ∧ k < 2^depth * (node+1) := by
  induction depth generalizing node with
  | zero =>
    unfold activeTreeLeaves at hk
    split at hk <;> simp_all
  | succ depth ih =>
    rw [activeTreeLeaves, List.mem_append] at hk
    rw [pow_succ]
    have heq : 2^depth*2*(node+1) = 2^depth*(2*node+1+1) := by ring
    have hlo : 2^depth*2*node = 2^depth*(2*node) := by ring
    rw [heq,hlo]
    rcases hk with hl | hr
    · obtain ⟨ha,hb⟩ := ih _ hl
      exact ⟨ha,hb.trans_le (Nat.mul_le_mul_left _ (by omega))⟩
    · obtain ⟨ha,hb⟩ := ih _ hr
      exact ⟨(Nat.mul_le_mul_left _ (by omega)).trans ha,hb⟩

private theorem activeTreeLeaves_nodup (alive : ℕ → Bool) (depth node : ℕ) :
    (activeTreeLeaves alive depth node).Nodup := by
  induction depth generalizing node with
  | zero => unfold activeTreeLeaves; split <;> simp
  | succ depth ih =>
    rw [activeTreeLeaves,List.nodup_append]
    refine ⟨ih _,ih _,?_⟩
    intro k hl j hr he
    subst j
    exact (not_lt_of_ge (activeTreeLeaves_range alive depth _ k hr).1)
      (activeTreeLeaves_range alive depth _ k hl).2

private theorem activeTreeLeaves_remove (alive : ℕ → Bool) (depth node leaf : ℕ) :
    activeTreeLeaves (Function.update alive leaf false) depth node =
      (activeTreeLeaves alive depth node).filter (fun k => k ≠ leaf) := by
  induction depth generalizing node with
  | zero =>
    by_cases he : node = leaf
    · subst node
      simp [activeTreeLeaves]
    · cases hAlive : alive node <;> simp [activeTreeLeaves,he,hAlive]
  | succ depth ih =>
    simp only [activeTreeLeaves,List.filter_append,ih]

private theorem addAlongRankPath_at (mem : ℕ → ℝ) (base : ℕ) (δ : ℝ) (path : List ℕ)
    (hd : path.Nodup) (node : ℕ) :
    addAlongRankPath mem base δ path (base+node) =
      mem (base+node) + if node ∈ path then δ else 0 := by
  classical
  induction path generalizing mem with
  | nil => simp [addAlongRankPath]
  | cons x xs ih =>
    have hds := List.nodup_cons.mp hd
    simp only [addAlongRankPath]
    rw [ih _ hds.2]
    by_cases he : node = x
    · subst node
      simp [hds.1]
    · have hidx : base+node ≠ base+x := by omega
      simp [he,hidx]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem onlineCorePrefix_step (code : List ArithmeticInstruction) (tail : OnlineProgram)
    (n m b T : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc < code.length)
    (hdone : s.done = false) (hh : s.machine.halted = false) :
    onlineStep (onlineCorePrefix code tail) n m b T η G dec S ω s =
      {s with machine := arithmeticStep code s.machine, work := s.work + 1} := by
  have hfit : s.machine.pc < (code.map OnlineInstruction.core).length := by simpa using hpc
  have hcode : (onlineCorePrefix code tail)[s.machine.pc]? =
      some (.core code[s.machine.pc]) := by
    unfold onlineCorePrefix
    rw [List.getElem?_append_left hfit, List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  simp [onlineStep, hdone, hh, hcode, arithmeticStep, List.getElem?_eq_getElem hpc]

private theorem onlineCorePrefix_iterate (code : List ArithmeticInstruction) (tail : OnlineProgram)
    (n m b T k : ℕ) (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hdone : s.done = false)
    (hrunning : ((arithmeticStep code)^[k] s.machine).halted = false) :
    (onlineStep (onlineCorePrefix code tail) n m b T η G dec S ω)^[k] s =
      {s with machine := (arithmeticStep code)^[k] s.machine, work := s.work + k} := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := (arithmeticStep code)^[k] s.machine
    change ((arithmeticStep code)^[k+1] s.machine).halted = false at hrunning
    rw [Function.iterate_succ_apply'] at hrunning ⊢
    change (arithmeticStep code a).halted = false at hrunning
    have ha : a.halted = false := by
      cases h : a.halted with
      | false => rfl
      | true => simp [arithmeticStep, h] at hrunning
    have hfit : a.pc < code.length := by
      by_contra h
      have hget : code[a.pc]? = none := List.getElem?_eq_none (by omega)
      simp [arithmeticStep, ha, hget] at hrunning
    rw [ih ha]
    have hstep := onlineCorePrefix_step code tail n m b T η G dec S ω
      {s with machine := a, work := s.work + k} hfit hdone ha
    have hcomm : (arithmeticStep code)^[k] (arithmeticStep code s.machine) =
        arithmeticStep code ((arithmeticStep code)^[k] s.machine) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    simpa only [a, Nat.add_assoc, Function.iterate_succ_apply', hcomm] using hstep

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem incidentForestMask_empty (G : Graph) (d : ℕ) :
    incidentForestMask G d (fun _ => false) = fun _ _ => false := by
  funext v l; simp [incidentForestMask]

/-- Updating a dense input edge changes exactly its two copies, at the same
leaf offset in the two vertex trees. This is also the deletion invariant. -/
private theorem incidentForestMask_update (G : Graph) (d i : ℕ) (hi : i < G.length)
    (live : ℕ → Bool) (flag : Bool) (hne : G[i].u ≠ G[i].v) :
    let masks := incidentForestMask G d live
    let leaf := 2^d+i
    incidentForestMask G d (Function.update live i flag) =
      Function.update (Function.update masks G[i].u (Function.update (masks G[i].u) leaf flag))
        G[i].v (Function.update (masks G[i].v) leaf flag) := by
  funext u l
  by_cases hl : l = 2^d+i
  · subst l
    by_cases hu : u = G[i].u <;> by_cases hv : u = G[i].v <;>
      simp_all [incidentForestMask,List.getD_eq_getElem?_getD,hi,eq_comm]
  · have off : 2^d ≤ l → l-2^d ≠ i := by omega
    by_cases lb : 2^d ≤ l
    · have noti := off lb
      by_cases hu : u = G[i].u <;> by_cases hv : u = G[i].v <;>
        simp [hu,hv,hl,incidentForestMask,Function.update_of_ne noti,hne,hne.symm]
    · by_cases hu : u = G[i].u <;> by_cases hv : u = G[i].v <;>
        simp [hu,hv,hl,incidentForestMask,lb,hne,hne.symm]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- A complete heap path visits at most one node at each depth. -/
private theorem counter_path_depth (parents : ℕ → ℕ) (links node : ℕ) (path : List ℕ)
    (hchain : RankParentChain parents links node path)
    (hheap : ∀ v ∈ path, parents (links+v) = v / 2) :
    path.length ≤ node.log2+1 := by
  induction path generalizing node with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨rfl,hpositive,htail⟩ := hchain
    rw [hheap node List.mem_cons_self] at htail
    cases rest with
    | nil => simp
    | cons y rest =>
      have hp : 0 < node / 2 := by
        obtain ⟨he,hy,_⟩ := htail
        omega
      have hb := ih _ htail (fun v hv => hheap v (List.mem_cons_of_mem _ hv))
      have hshift : node >>> 1 = node / 2 := by simp [Nat.shiftRight_eq_div_pow]
      have hlog := Nat.log2_eq_succ_log2_shiftRight (n := node) (by rw [hshift]; omega)
      rw [hshift] at hlog
      simp only [List.length_cons] at hb ⊢
      omega

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem listNext_cons (h : ℕ) (l : List ℕ) (x : ℕ) :
    listNext (h :: l) x = if h = x then l.headD 0 else listNext l x := by
  cases l with
  | nil => simp [listNext]
  | cons y rest => simp [listNext]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_le {node x : ℕ} (hx : x ∈ heapUpdatePath node) : x ≤ node := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hx
    split at hx
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact le_rfl
      · exact (ih (n/2) (by omega) ht).trans (by omega)

private theorem heapUpdatePath_nodup (node : ℕ) : (heapUpdatePath node).Nodup := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath]
    split
    · simp
    · apply List.nodup_cons.mpr
      refine ⟨fun hx => ?_, ih (n/2) (by omega)⟩
      have := heapUpdatePath_le hx
      omega

private theorem heapUpdatePath_chain (parents : ℕ → ℕ) (base node : ℕ)
    (hlinks : ∀ x ∈ heapUpdatePath node, parents (base+x) = x/2) :
    RankParentChain parents base node (heapUpdatePath node) := by
  induction node using Nat.strong_induction_on with
  | h n ih =>
    rw [heapUpdatePath] at hlinks ⊢
    split at hlinks
    · rename_i hzero
      simp [hzero,RankParentChain]
    · rename_i hpos
      simp only [if_neg hpos,RankParentChain]
      refine ⟨trivial, by omega, ?_⟩
      rw [hlinks n List.mem_cons_self]
      exact ih (n/2) (by omega) (fun x hx => hlinks x (List.mem_cons_of_mem _ hx))

private theorem heapUpdatePath_length (node : ℕ) : (heapUpdatePath node).length ≤ node.log2+1 := by
  let parents := fun x : ℕ => x/2
  have hlinks : ∀ x ∈ heapUpdatePath node, parents (0+x) = x/2 := by simp [parents]
  exact counter_path_depth parents 0 node _ (heapUpdatePath_chain parents 0 node hlinks) hlinks

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem saveIncident_correct (s : ArithmeticState) (xs : List ℕ) (next dst : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0) (hone : s.nr 133 = 1)
    (hn : s.nr 105 = next) (hd : s.nr 145 = dst) (hcur : s.nr 144 = xs.headD 0)
    (hnd : xs.Nodup) (hpos : ∀ x ∈ xs, 0 < x)
    (hnext : ∀ x ∈ xs, s.nm (next+x) = listNext xs x)
    (hsep : ∀ x ∈ xs, next+x < dst) :
    let a := (arithmeticStep saveIncidentCode)^[6*xs.length+1] s
    a.pc = 6 ∧ a.halted = false ∧ a.nr 145 = dst+xs.length ∧
      (∀ i, i ≠ 144 → i ≠ 145 → i ≠ 146 → a.nr i = s.nr i) ∧
      a.rm = s.rm ∧ a.rr = s.rr ∧
      (∀ i (hi : i < xs.length), a.nm (dst+i) = xs[i]) ∧
      ∀ j, j < dst ∨ dst+xs.length ≤ j → a.nm j = s.nm j := by
  induction xs generalizing s dst with
  | nil => simp [arithmeticStep,saveIncidentCode,hpc,hh,hcur,hz,hd]
  | cons x xs ih =>
    have hx := hpos x List.mem_cons_self
    have hxlt := hsep x List.mem_cons_self
    have link := hnext x List.mem_cons_self
    rw [listNext_cons,if_pos rfl] at link
    change s.nr 144 = x at hcur
    let t := {s with pc := 0, nr := Function.update (Function.update (Function.update s.nr 146 (next+x)) 144 (xs.headD 0)) 145 (dst+1), nm := Function.update s.nm dst x}
    have first : (arithmeticStep saveIncidentCode)^[6] s = t := by
      simp [Function.iterate_succ_apply',arithmeticStep,saveIncidentCode,hpc,hh,hz,hone,hn,hd,hcur,
        Nat.not_le_of_lt hx,Function.update_of_ne (Nat.ne_of_lt hxlt),link,t]
    have sep (j) (hj : j ∈ xs) := hsep j (List.mem_cons_of_mem _ hj)
    have links (j) (hj : j ∈ xs) : t.nm (next+j) = listNext xs j := by
      have ne : x ≠ j := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hj)
      have hj' := hnext j (List.mem_cons_of_mem _ hj)
      simpa [t,Function.update_of_ne (Nat.ne_of_lt (sep j hj)),listNext_cons,ne] using hj'
    have tail := ih t (dst+1) rfl hh (by simp [t,hz]) (by simp [t,hone]) (by simp [t,hn])
      (by simp [t]) (by simp [t]) (List.nodup_cons.mp hnd).2
      (fun j hj => hpos j (List.mem_cons_of_mem _ hj)) links (fun j hj => by have := sep j hj; omega)
    dsimp only at tail ⊢
    rw [show 6*(x::xs).length+1 = (6*xs.length+1)+6 by simp; omega,
      Function.iterate_add_apply,first]
    obtain ⟨hp,ht,hdst,hr,hm,hrr,buf,frame⟩ := tail
    refine ⟨hp,ht,hdst.trans (by simp; omega),?_,hm,hrr,?_,?_⟩
    · intro i ha hb hc
      exact (hr i ha hb hc).trans (by simp [t,ha,hb,hc])
    · intro i hi
      cases i with
      | zero => simpa [t] using frame dst (Or.inl (by omega))
      | succ j =>
        have hj : j < xs.length := by simpa using hi
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using buf j hj
    · intro i hi
      have hne : i ≠ dst := by simp only [List.length_cons] at hi; omega
      have he := frame i (by simp only [List.length_cons] at hi; omega)
      simpa [t,hne] using he

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem ValidActiveTree.of_agree_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)) :
    ValidActiveTree rm' base alive d node := by
  induction d generalizing node with
  | zero =>
    change rm' (base + node) = _
    rw [hrm node (by simp)]; exact hv
  | succ d ih =>
    refine ⟨?_, ih (2 * node) hv.2.1 ?_, ih (2 * node + 1) hv.2.2 ?_⟩
    · change rm' (base + node) = _
      have hn : node < 2 ^ (d + 1) * (node + 1) := by
        have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      rw [hrm node hn]; exact hv.1
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1) := hx
        _ ≤ 2 ^ d * (2 * node + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * 2 ^ d * (node + 1) := by ring
    · intro x hx
      apply hrm x
      rw [pow_succ']
      calc x < 2 ^ d * (2 * node + 1 + 1) := hx
        _ = 2 * 2 ^ d * (node + 1) := by ring

private theorem addAlongRankPath_outside (mem : ℕ → ℝ) (base addr : ℕ) (δ : ℝ)
    (path : List ℕ) (h : ∀ x ∈ path, addr ≠ base+x) :
    addAlongRankPath mem base δ path addr = mem addr := by
  induction path generalizing mem with
  | nil => rfl
  | cons x rest ih =>
    rw [addAlongRankPath,ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact Function.update_of_ne (h x List.mem_cons_self) _ _

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Inserting a previously inactive leaf increments exactly one count per
level. The same rank update kernel handles insertion and deletion. -/
private theorem heapTree_insert (mem : ℕ → ℝ) (alive : ℕ → Bool) (base leaf depth : ℕ)
    (hinactive : alive leaf = false)
    (hlo : 2^depth ≤ leaf) (hhi : leaf < 2^depth*2)
    (htree : ValidActiveTree mem base alive depth 1) :
    ValidActiveTree (addAlongRankPath mem base 1 (heapUpdatePath leaf)) base
      (Function.update alive leaf true) depth 1 := by
  let next := Function.update alive leaf true
  have hundo : Function.update next leaf false = alive := by
    funext i
    by_cases he : i = leaf <;> simp [next,he,hinactive]
  have hmark := heapUpdatePath_marks next leaf depth 1 1 (by simp [next])
    (by decide) le_rfl (by decide) (by simpa using hlo) (by simpa using hhi)
  have step (d v : ℕ) (ht : ValidActiveTree mem base alive d v)
      (hm : MarksActiveAncestors next leaf (heapUpdatePath leaf) d v) :
      ValidActiveTree (addAlongRankPath mem base 1 (heapUpdatePath leaf)) base next d v := by
    have root (k u : ℕ) (hc : mem (base+u) = (activeTreeLeaves alive k u).length)
        (hp : u ∈ heapUpdatePath leaf ↔ leaf ∈ activeTreeLeaves next k u) :
        addAlongRankPath mem base 1 (heapUpdatePath leaf) (base+u) =
          (activeTreeLeaves next k u).length := by
      let xs := activeTreeLeaves next k u
      have herase : activeTreeLeaves alive k u = xs.erase leaf := by
        rw [List.Nodup.erase_eq_filter (activeTreeLeaves_nodup next k u)]
        have hr := activeTreeLeaves_remove next k u leaf
        rw [hundo] at hr
        rw [hr]
        apply List.filter_congr
        intro i _
        by_cases he : i = leaf <;> simp [he]
      rw [addAlongRankPath_at _ _ _ _ (heapUpdatePath_nodup _) _,hc,herase]
      by_cases hu : u ∈ heapUpdatePath leaf
      · have hx : leaf ∈ xs := hp.mp hu
        have hlen : (xs.erase leaf).length + 1 = xs.length := by
          rw [List.length_erase_of_mem hx]
          have := List.length_pos_of_mem hx
          omega
        rw [if_pos hu]
        exact_mod_cast hlen
      · have hf : leaf ∉ xs := mt hp.mpr hu
        rw [if_neg hu,List.erase_of_not_mem hf,add_zero]
    induction d generalizing v with
    | zero => exact root 0 v ht hm
    | succ d ih => exact ⟨root _ _ ht.1 hm.1,ih _ ht.2.1 hm.2.1,ih _ ht.2.2 hm.2.2⟩
  exact step depth 1 htree hmark

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem realToNat_enter (depth : ℕ) (x : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h13 : s.nr 13 = depth) (h60 : s.rr 60 = x) :
    let a := (arithmeticStep realToNatKernel)^[3] s
    a.pc = 3 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 16 = 1 ∧
    a.nr 17 = depth ∧ a.nr 40 = 0 ∧ a.rr 60 = x ∧
    (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
    (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
    a.nm = s.nm ∧ a.rm = s.rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.iterate_succ_apply', arithmeticStep, realToNatKernel, hpc, hh, h0, h13, h60,
      Function.update_apply] <;>
    (try (intro r hr; split_ifs <;> omega))

private theorem realToNatKernel_correct (depth x : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h13 : s.nr 13 = depth) (h60 : s.rr 60 = (x : ℝ))
    (hx : x < 2 ^ (depth + 1)) :
    ∃ steps ≤ 3 + (depth + 1) * (5 * depth + 10),
      let a := (arithmeticStep realToNatKernel)^[steps] s
      a.pc = 17 ∧ a.halted = false ∧ a.nr 40 = x ∧
      (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by
  have hpre := realToNat_enter depth (x : ℝ) s hpc hh h0 h13 h60
  set s1 := (arithmeticStep realToNatKernel)^[3] s
  obtain ⟨k, hk, hpc', hh', h40', hnr', hrr', hnm', hrm'⟩ :=
    realToNat_outer_loop depth x 0 s1
      hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2.1 hx
  refine ⟨k + 3, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  refine ⟨hpc', hh', by simpa [s1] using h40', ?_, ?_, hnm'.trans hpre.2.2.2.2.2.2.2.2.2.1,
    hrm'.trans hpre.2.2.2.2.2.2.2.2.2.2⟩
  · intro r hr
    exact (hnr' r hr).trans (hpre.2.2.2.2.2.2.2.1 r hr)
  · intro r hr60 hr64
    exact (hrr' r hr60 hr64).trans (hpre.2.2.2.2.2.2.2.2.1 r hr60 hr64)

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private def gapInstrFrameCheck (i : ArithmeticInstruction) : Bool :=
  match i with
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ =>
      decide (42 ≤ d ∧ d ≤ 47)
  | .natStore .. | .realStore .. => true
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ | .realDiv d _ _ | .realLoad d _ =>
      decide (42 ≤ d ∧ d ≤ 44)
  | .natBranch .. | .realBranch .. | .jump .. | .halt => true

private theorem gapKernel_frame_check :
    ∀ i ∈ gapKernel, gapInstrFrameCheck i = true := by
  decide

private theorem gapKernel_extra_frame (k : ℕ) (s : ArithmeticState) :
    (∀ r, r < 42 ∨ 48 ≤ r → ((arithmeticStep gapKernel)^[k] s).nr r = s.nr r) ∧
    (∀ r, r < 42 ∨ 45 ≤ r → ((arithmeticStep gapKernel)^[k] s).rr r = s.rr r) := by
  induction k generalizing s with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    have hstep :
        (∀ r, r < 42 ∨ 48 ≤ r → (arithmeticStep gapKernel s).nr r = s.nr r) ∧
        (∀ r, r < 42 ∨ 45 ≤ r → (arithmeticStep gapKernel s).rr r = s.rr r) := by
      cases hh : s.halted with
      | true => simp [arithmeticStep, hh]
      | false =>
        cases hget : gapKernel[s.pc]? with
        | none => simp [arithmeticStep, hh, hget]
        | some ins =>
          have hchk := gapKernel_frame_check ins (List.mem_of_getElem? hget)
          cases ins <;> simp [gapInstrFrameCheck] at hchk <;> simp [arithmeticStep, hh, hget]
          all_goals
            first
            | exact fun r hr => Function.update_of_ne (by omega) _ _
            | exact fun r hr => Function.update_of_ne (by omega) _ _
            | (split <;> exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
            | exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨hnr, hrr⟩ := ih (arithmeticStep gapKernel s)
    simp only [Function.iterate_succ_apply]
    exact ⟨fun r hr => (hnr r hr).trans (hstep.1 r hr),
      fun r hr => (hrr r hr).trans (hstep.2 r hr)⟩

private theorem local_gap_draw (tail : OnlineProgram) (n m b T : ℕ)
    (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc = 32)
    (hpos : 0 < s.machine.nr 40) (hz : s.machine.nr 43 = 0)
    (hd : s.done = false) (hh : s.machine.halted = false) :
    (onlineStep (GuardedGapCollector.gapCollectorProgram tail) n m b T η G dec S ω)^[3] s =
      {s with
        machine := {s.machine with
          pc := 0
          rr := Function.update s.machine.rr 41 (ω s.history.2.2.length)}
        history := (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length])
        work := s.work + 3} := by
  simp [Function.iterate_succ_apply', onlineStep, GuardedGapCollector.gapCollectorProgram,
    onlineCorePrefix, gapKernel, GuardedGapCollector.gapCollectorCode, hpc, hd, hh,
    arithmeticStep, Nat.add_assoc, hz, hpos.not_ge]

private theorem local_gap_finish (tail : OnlineProgram) (n m b T : ℕ)
    (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc = 25)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hend : s.machine.nr 40 ≤ s.machine.nr 42) :
    onlineStep (GuardedGapCollector.gapCollectorProgram tail) n m b T η G dec S ω s =
      {s with machine := {s.machine with pc := 35}, work := s.work + 1} := by
  simp [onlineStep, GuardedGapCollector.gapCollectorProgram, onlineCorePrefix,
    gapKernel, GuardedGapCollector.gapCollectorCode, hpc, hd, hh, arithmeticStep, hend]

private theorem local_gap_append (tail : OnlineProgram) (n m b T : ℕ)
    (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc = 25)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h1 : s.machine.nr 44 = 1) (hmore : s.machine.nr 42 < s.machine.nr 40) :
    let q := s.machine
    let i := q.nr 52 + q.nr 42
    let p := q.nr 51
    let regs := Function.update
      (Function.update (Function.update q.nr 51 (p + 1)) 52 (i + 1)) 40 (q.nr 40 - q.nr 42 - 1)
    (onlineStep (GuardedGapCollector.gapCollectorProgram tail) n m b T η G dec S ω)^[7] s =
    {s with
      machine := {q with pc := 32, nr := regs, nm := Function.update q.nm p i}
      work := s.work + 7} := by
  simp [Function.iterate_succ_apply', onlineStep, GuardedGapCollector.gapCollectorProgram,
    onlineCorePrefix, gapKernel, GuardedGapCollector.gapCollectorCode, hpc, hd, hh,
    arithmeticStep, h1, hmore.not_ge, Nat.add_assoc]
  funext r
  by_cases h40 : r = 40
  · simp [h40]
  by_cases h51 : r = 51
  · simp [h51]
  by_cases h52 : r = 52
  · simp [h52]
  simp [Function.update_apply, h40, h51, h52]

private theorem writeSelectedPositions_congr_below_local (mem mem' : ℕ → ℕ)
    (base position : ℕ) (positions : List ℕ) (hmem : ∀ i < base, mem i = mem' i) :
    ∀ i < base, writeSelectedPositions mem position positions i =
      writeSelectedPositions mem' position positions i := by
  induction positions generalizing mem mem' position with
  | nil => exact hmem
  | cons p rest ih =>
    apply ih
    intro i hi
    by_cases he : i = position
    · simp [he]
    · simp [Function.update_apply, he, hmem i hi]

private theorem gap_log2_le_local {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases hzero : a = 0
  · simp [hzero]
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr ((Nat.log2_self_le hzero).trans h)

set_option maxHeartbeats 1000000 in
private theorem gapCollector_with_frame_and_trace (tail : OnlineProgram) (n m b T cap base : ℕ)
    (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (q : ℝ)
    (s : InteractionState) (position offset length : ℕ)
    (hin : GapCollectorInput s q base position offset length) (hz : s.machine.nr 43 = 0)
    (hcap : length ≤ cap) (hspace : position + length ≤ base)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hω : ∀ i, ω i ∈ Set.Ico (0 : ℝ) 1) :
    let selected := gapSelect q ω s.history.2.2.length offset length
    ∃ steps ≤ (19 + 18 * (cap.log2 + 1)) * (selected.length + 1),
      GapDrawTrace (onlineStep (GuardedGapCollector.gapCollectorProgram tail) n m b T η G dec S ω)
        s steps q ω s.history.2.2.length length ∧
      (let a := (onlineStep (GuardedGapCollector.gapCollectorProgram tail) n m b T η G dec S ω)^[steps] s
      a.machine.pc = 35 ∧ a.machine.nr 51 = position + selected.length ∧
        (∀ j < base, a.machine.nm j = writeSelectedPositions s.machine.nm position selected j) ∧
        (∀ addr < base, a.machine.rm addr = s.machine.rm addr) ∧
        (∀ r, r < 40 ∨ 53 ≤ r → a.machine.nr r = s.machine.nr r) ∧
        (∀ r, r < 40 ∨ 45 ≤ r → a.machine.rr r = s.machine.rr r) ∧
        a.work = s.work + steps ∧
        a.history.2.2.length = s.history.2.2.length + GuardedGapCollector.draws q ω s.history.2.2.length length ∧
        a.history.1 = s.history.1 ∧ a.history.2.1 = s.history.2.1 ∧
        a.G = s.G ∧ a.outputs = s.outputs ∧ a.message = s.message ∧
        a.done = false ∧ a.machine.halted = false) := by
  induction length using Nat.strong_induction_on generalizing s position offset with
  | h length ih =>
    let step := onlineStep (GuardedGapCollector.gapCollectorProgram tail) n m b T η G dec S ω
    by_cases hzero : length = 0
    · subst length
      have hs : step s = {s with machine := {s.machine with pc := 35}, work := s.work + 1} := by
        simp [step, onlineStep, GuardedGapCollector.gapCollectorProgram, onlineCorePrefix, gapKernel,
          GuardedGapCollector.gapCollectorCode, hin.pc, hin.pending, hin.running, hin.length_reg,
          hz, arithmeticStep]
      have hsel : gapSelect q ω s.history.2.2.length offset 0 = [] := by rw [gapSelect]; simp
      rw [hsel]
      change ∃ steps ≤ _, GapDrawTrace step s steps q ω _ _ ∧ _
      refine ⟨1, by simp <;> omega, ?_⟩
      constructor
      · intro j rem h
        cases h with
        | first h => omega
        | later hit _ => omega
      have hs' : onlineStep (GuardedGapCollector.gapCollectorProgram tail) n m b T η G dec S ω s =
          {s with machine := {s.machine with pc := 35}, work := s.work + 1} := hs
      rw [Function.iterate_one, hs', GuardedGapCollector.draws]
      simp [hin.position_reg, hin.pending, hin.running, writeSelectedPositions]
    let draw := s.history.2.2.length
    let u := ω draw
    let a := step^[3] s
    have ha : a =
        {s with
          machine := {s.machine with pc := 0, rr := Function.update s.machine.rr 41 u}
          history := (s.history.1, s.history.2.1, s.history.2.2 ++ [u])
          work := s.work + 3} :=
      local_gap_draw tail n m b T η G dec S ω s hin.pc
        (by simpa [hin.length_reg] using Nat.pos_of_ne_zero hzero) hz hin.pending hin.running
    have hfirst : (step s).machine.pc = 33 ∧ (step s).machine.nr 40 = length ∧
        (step s).history.2.2.length = draw ∧ (step s).done = false ∧ (step s).machine.halted = false := by
      have hpos : ¬s.machine.nr 40 ≤ s.machine.nr 43 := by rw [hin.length_reg,hz]; omega
      simp [step,onlineStep,GuardedGapCollector.gapCollectorProgram,onlineCorePrefix,gapKernel,
        GuardedGapCollector.gapCollectorCode,hin.pc,hin.pending,hin.running,arithmeticStep,hpos,
        hin.length_reg,hz,hzero,draw]
    have hpc : a.machine.pc = 0 := by rw [ha]
    have had : a.done = false := by rw [ha]; exact hin.pending
    have hah : a.machine.halted = false := by rw [ha]; exact hin.running
    have hal : a.machine.nr 40 = length := by rw [ha]; exact hin.length_reg
    have hab : a.machine.nr 41 = base := by rw [ha]; exact hin.base_reg
    have haq : a.machine.rr 40 = q := by rw [ha]; simpa using hin.q_reg
    have hau : a.machine.rr 41 = u := by rw [ha]; simp
    let g := geometricGap q u length
    obtain ⟨k, hk, hri, hpc', hgap, hfr⟩ :=
      gapKernel_correct a.machine length base q u hpc hah hal hab haq hau hq (hω draw)
    let v := step^[k] a
    have hv_eq : v =
        {a with machine := (arithmeticStep gapKernel)^[k] a.machine, work := a.work + k} := by
      change step^[k] a = _
      exact onlineCorePrefix_iterate gapKernel (GuardedGapCollector.gapCollectorCode ++ tail)
        n m b T k η G dec S ω a had hri.running
    obtain ⟨hk_nr, hk_rr⟩ := gapKernel_extra_frame k a.machine
    have hvnr : ∀ r, r < 42 ∨ 48 ≤ r → v.machine.nr r = a.machine.nr r := by
      intro r hr; rw [hv_eq]; exact hk_nr r hr
    have hvrr : ∀ r, r < 42 ∨ 45 ≤ r → v.machine.rr r = a.machine.rr r := by
      intro r hr; rw [hv_eq]; exact hk_rr r hr
    have hp : v.machine.nr 51 = position := by
      rw [hv_eq]
      exact (hfr.natural_reg 51 (by decide)).trans (by rw [ha]; exact hin.position_reg)
    have he : v.machine.nr 52 = offset := by
      rw [hv_eq]
      exact (hfr.natural_reg 52 (by decide)).trans (by rw [ha]; exact hin.offset_reg)
    have hvMem (j : ℕ) (hj : j < base) : v.machine.nm j = s.machine.nm j := by
      rw [hv_eq]; exact (hfr.natural_mem j hj).trans (by rw [ha])
    have hvRMem (j : ℕ) (hj : j < base) : v.machine.rm j = s.machine.rm j := by
      rw [hv_eq]; exact (hfr.real_mem j hj).trans (by rw [ha])
    have hvpc : v.machine.pc = 25 := by rw [hv_eq]; exact hpc'
    have hvgap : v.machine.nr 42 = g := by rw [hv_eq]; exact hgap
    have hvlen : v.machine.nr 40 = length := by rw [hv_eq]; exact hri.length_reg
    have hvbase : v.machine.nr 41 = base := by rw [hv_eq]; exact hri.base_reg
    have hvone : v.machine.nr 44 = 1 := by rw [hv_eq]; exact hri.one_reg
    have hvzero : v.machine.nr 43 = 0 := by rw [hv_eq]; exact hri.zero_reg
    have hvrun : v.machine.halted = false := by rw [hv_eq]; exact hri.running
    have hvq : v.machine.rr 40 = q := by rw [hv_eq]; exact hri.q_reg
    have hvdon : v.done = false := by rw [hv_eq]; exact had
    have hvhist : v.history = a.history := by rw [hv_eq]
    have hvG : v.G = a.G := by rw [hv_eq]
    have hvo : v.outputs = a.outputs := by rw [hv_eq]
    have hvm : v.message = a.message := by rw [hv_eq]
    have hdraw : v.history.2.2.length = draw + 1 := by rw [hvhist, ha]; simp [draw]
    have hcount := Nat.mul_le_mul_left 18 (Nat.add_le_add_right (gap_log2_le_local hcap) 1)
    have hcost' : v.work = s.work + 3 + k := by rw [hv_eq, ha]
    by_cases hhit : g < length
    · let pos1 := offset + g
      let len := length - g - 1
      let w := step^[7] v
      have hw : w =
          {v with
            machine := {v.machine with
              pc := 32
              nr := Function.update
                (Function.update (Function.update v.machine.nr 51 (position + 1)) 52 (pos1 + 1)) 40 len
              nm := Function.update v.machine.nm position pos1}
            work := v.work + 7} := by
        have hw' := local_gap_append tail n m b T η G dec S ω v hvpc hvdon hvrun
          hvone (by rwa [hvgap, hvlen])
        change w = _ at hw'
        simpa [hp, he, hvgap, hvlen, pos1, len] using hw'
      have hwi : GapCollectorInput w q base (position + 1) (pos1 + 1) len := by
        rw [hw]
        refine ⟨rfl, by simp, ?_, by simp, by simp, hvq, hvrun, hvdon⟩
        simpa using hvbase
      have hless : len < length := by dsimp [len]; omega
      have hlen : len ≤ cap := hless.le.trans hcap
      have hspace' : position + 1 + len ≤ base := by dsimp [len]; omega
      have hwzero : w.machine.nr 43 = 0 := by rw [hw]; exact hvzero
      obtain ⟨r, hr, result⟩ := ih len hless w (position + 1) (pos1 + 1) hwi hwzero hlen hspace'
      let picked := gapSelect q ω (draw + 1) (pos1 + 1) len
      have hwDraw : w.history.2.2.length = draw + 1 := by rw [hw]; exact hdraw
      rw [hwDraw] at hr result
      change r ≤ (19 + 18 * (cap.log2 + 1)) * (picked.length + 1) at hr
      have hselect : gapSelect q ω draw offset length = pos1 :: picked := by
        rw [gapSelect]; exact if_pos hhit
      change ∃ steps ≤ _, GapDrawTrace step s steps q ω _ _ ∧ _
      rw [show s.history.2.2.length = draw from rfl, hselect]
      refine ⟨r + (7 + (k + 3)), ?_, ?_⟩
      · let unitCost := 19 + 18 * (cap.log2 + 1)
        change r + (7 + (k + 3)) ≤ unitCost * (picked.length + 1 + 1)
        change r ≤ unitCost * (picked.length + 1) at hr
        have hper : k + 10 ≤ unitCost := by dsimp [unitCost]; omega
        rw [Nat.mul_succ]
        exact Nat.add_le_add hr (by omega)
      obtain ⟨trace,result⟩ := result
      constructor
      · intro j rem h
        cases h with
        | first _ => exact ⟨1,by omega,by simpa only [Function.iterate_one] using hfirst⟩
        | later _ tail =>
          obtain ⟨t,ht,hh⟩ := trace _ _ tail
          refine ⟨t + (7 + (k + 3)),by omega,?_⟩
          simpa only [Function.iterate_add_apply] using hh
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
      obtain ⟨hret, hpos, hmem, hrmem, hnr_f, hrr_f, hwork, hnum, hhistN, hhistR, hVG, hVo, hVm, hVd, hVh⟩ := result
      refine ⟨hret, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hVd, hVh⟩
      · rw [hpos, List.length_cons]
        change position + 1 + picked.length = position + (picked.length + 1)
        omega
      · intro j hj
        rw [hmem j hj, writeSelectedPositions]
        apply writeSelectedPositions_congr_below_local _ _ base _ _ _ j hj
        intro i hi
        rw [hw]
        by_cases hei : i = position
        · simp [hei]
        · simp [Function.update_apply, hei, hvMem i hi]
      · intro addr hadr
        rw [hrmem addr hadr, hw]
        exact hvRMem addr hadr
      · intro reg hreg
        rw [hnr_f reg hreg, hw]
        simp only [Function.update_apply, show reg ≠ 40 by omega, show reg ≠ 52 by omega,
          show reg ≠ 51 by omega, ↓reduceIte]
        rw [hvnr reg (by omega), ha]
      · intro reg hreg
        rw [hrr_f reg hreg, hw]
        rw [hvrr reg (by omega), ha]
        simp [Function.update_apply, show reg ≠ 41 by omega]
      · rw [hwork, hw]
        change v.work + 7 + r = s.work + _
        rw [hcost']; omega
      · rw [hnum]
        change draw + 1 + GuardedGapCollector.draws q ω (draw + 1) len =
          draw + GuardedGapCollector.draws q ω draw length
        have hdraws : GuardedGapCollector.draws q ω draw length =
            1 + GuardedGapCollector.draws q ω (draw + 1) len := by
          rw [GuardedGapCollector.draws, dif_neg hzero]
          change (if _ : g < length then 1 + GuardedGapCollector.draws q ω (draw + 1) len else 1) = _
          rw [dif_pos hhit]
        rw [hdraws]; omega
      · rw [hhistN, hw, hvhist, ha]
      · rw [hhistR, hw, hvhist, ha]
      · rw [hVG, hw, hvG, ha]
      · rw [hVo, hw, hvo, ha]
      · rw [hVm, hw, hvm, ha]
    · have hselect : gapSelect q ω draw offset length = [] := by
        rw [gapSelect]; exact if_neg hhit
      have hdone : step v = {v with machine := {v.machine with pc := 35}, work := v.work + 1} :=
        local_gap_finish tail n m b T η G dec S ω v hvpc hvdon hvrun (by rw [hvlen, hvgap]; omega)
      change ∃ steps ≤ _, GapDrawTrace step s steps q ω _ _ ∧ _
      rw [show s.history.2.2.length = draw from rfl, hselect]
      refine ⟨1 + (k + 3), ?_, ?_⟩
      · simp; omega
      constructor
      · intro j rem h
        cases h with
        | first _ => exact ⟨1,by omega,by simpa only [Function.iterate_one] using hfirst⟩
        | later hit _ => exact (hhit hit).elim
      have hrun : step^[1 + (k + 3)] s = step v := by
        rw [Function.iterate_add_apply, Function.iterate_one, Function.iterate_add_apply]
      rw [hrun, hdone]
      refine ⟨rfl, by simpa using hp, hvMem, hvRMem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hvdon, hvrun⟩
      · intro reg hreg
        rw [hvnr reg (by omega), ha]
      · intro reg hreg
        rw [hvrr reg (by omega), ha]
        simp [Function.update_apply, show reg ≠ 41 by omega]
      · change v.work + 1 = s.work + _
        rw [hcost']; omega
      · change v.history.2.2.length = draw + GuardedGapCollector.draws q ω draw length
        rw [hdraw, GuardedGapCollector.draws, dif_neg hzero]
        change _ = draw + (if _ : g < length then 1 + _ else 1)
        simp only [dif_neg hhit]
      · rw [hvhist, ha]
      · rw [hvhist, ha]
      · rw [hvG, ha]
      · rw [hvo, ha]
      · rw [hvm, ha]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem copyParentPath_once (s : ArithmeticState) (src dst node : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0)
    (hs : s.nr 76 = src) (hd : s.nr 70 = dst) (hn : s.nr 71 = node) (hp : 0 < node) :
    let a := (arithmeticStep copyParentPathKernel)^[6] s
    a.pc = 0 ∧ a.halted = false ∧ a.nr 0 = 0 ∧ a.nr 76 = src ∧ a.nr 70 = dst ∧
      a.nr 71 = s.nm (src+node) ∧
      a.nm = Function.update s.nm (dst+node) (s.nm (src+node)) ∧
      a.rm = s.rm ∧ a.rr = s.rr ∧
      ∀ i, i ≠ 71 → i ≠ 73 → i ≠ 74 → a.nr i = s.nr i := by
  simp [Function.iterate_succ_apply',arithmeticStep,copyParentPathKernel,
    hpc,hh,hz,hs,hd,hn,hp.not_ge]
  intro i h71 h73 h74
  simp [h71,h73,h74]

/-- Initialize all local parent pointers on the path. Both the shared
template and every address outside the copied path retain their contents. -/
private theorem copyParentPath_correct (s : ArithmeticState) (src dst node : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0)
    (hs : s.nr 76 = src) (hd : s.nr 70 = dst) (hn : s.nr 71 = node)
    (hlinks : ∀ x ∈ heapUpdatePath node, s.nm (src+x) = x/2)
    (hsep : ∀ x ∈ heapUpdatePath node, ∀ y ∈ heapUpdatePath node, src+x ≠ dst+y) :
    let a := (arithmeticStep copyParentPathKernel)^[6*(heapUpdatePath node).length+1] s
    a.pc = 6 ∧ a.halted = false ∧ a.rm = s.rm ∧ a.rr = s.rr ∧
      (∀ i, i ≠ 71 → i ≠ 73 → i ≠ 74 → a.nr i = s.nr i) ∧
      (∀ x ∈ heapUpdatePath node, a.nm (dst+x) = x/2) ∧
      ∀ i, (∀ x ∈ heapUpdatePath node, i ≠ dst+x) → a.nm i = s.nm i := by
  induction node using Nat.strong_induction_on generalizing s with
  | h node ih =>
    by_cases hzero : node = 0
    · rw [hzero] at hn ⊢
      rw [heapUpdatePath]
      simp [arithmeticStep,copyParentPathKernel,hpc,hh,hn,hz]
    · have hpath : heapUpdatePath node = node :: heapUpdatePath (node/2) := by
        rw [heapUpdatePath,if_neg hzero]
      rw [hpath] at hlinks hsep ⊢
      let t := (arithmeticStep copyParentPathKernel)^[6] s
      obtain ⟨htpc,hth,htz,hts,htd,htn,htm,htr,htrr,hregs⟩ :=
        copyParentPath_once s src dst node hpc hh hz hs hd hn (by omega)
      have htop := hlinks node List.mem_cons_self
      have htlinks (x) (hx : x ∈ heapUpdatePath (node/2)) : t.nm (src+x) = x/2 := by
        change ((arithmeticStep copyParentPathKernel)^[6] s).nm _ = _
        rw [htm,Function.update_of_ne (hsep x (.tail _ hx) node List.mem_cons_self)]; exact hlinks x (.tail _ hx)
      have hind := ih (node/2) (by omega) t htpc hth htz hts htd (htn.trans htop) htlinks
        (fun x hx y hy => hsep x (.tail _ hx) y (.tail _ hy))
      dsimp only at hind ⊢
      rw [show 6*(node :: heapUpdatePath (node/2)).length+1 =
          (6*(heapUpdatePath (node/2)).length+1)+6 by simp; omega, Function.iterate_add_apply]
      obtain ⟨hpc',hh',hr,hr',hreg,hin,hout⟩ := hind
      refine ⟨hpc',hh',hr.trans htr,hr'.trans htrr,fun i a b c => (hreg i a b c).trans (hregs i a b c),?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hout _ (fun y hy => by have := heapUpdatePath_le hy; omega)]
          change ((arithmeticStep copyParentPathKernel)^[6] s).nm _ = _
          rw [htm,Function.update_self,htop]
        · exact hin _ hx
      · intro i hx
        rw [hout _ (fun y hy => hx y (.tail _ hy))]
        change ((arithmeticStep copyParentPathKernel)^[6] s).nm _ = _
        rw [htm,Function.update_of_ne (hx node List.mem_cons_self)]

end AdaptiveRefresh.Main.RAMImplementation

end

section

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem incidentForest_empty (n arena d : ℕ) (nm : ℕ → ℕ) (rm : ℕ → ℝ)
    (hzero : ∀ j, arena ≤ j → rm j = 0) :
    IncidentForestInv n arena d (fun _ _ => false) nm rm := by
  have noLeaves (k node : ℕ) : activeTreeLeaves (fun _ => false) k node = [] := by
    induction k generalizing node with
    | zero => rfl
    | succ k ih => simp [activeTreeLeaves,ih]
  refine ⟨?_,by simp⟩
  intro u _
  have tree (k node : ℕ) : ValidActiveTree rm (vertexTreeBase arena d u) (fun _ => false) k node := by
    have z := hzero (vertexTreeBase arena d u+node) (by unfold vertexTreeBase; omega)
    induction k generalizing node with
    | zero => change rm _ = _; simp [z,noLeaves]
    | succ k ih => exact ⟨by simp [z,noLeaves],ih _ (by apply hzero; unfold vertexTreeBase; omega),
        ih _ (by apply hzero; unfold vertexTreeBase; omega)⟩
  exact tree d 1

private theorem vertexTreeBase_separate {arena d u v x y : ℕ} (hne : u ≠ v)
    (hx : x < 2^d*2) (hy : y < 2^d*2) :
    vertexTreeBase arena d u+x ≠ vertexTreeBase arena d v+y := by
  let stride := 2^d*2
  have monotone (i j : ℕ) (h : i < j) : i*stride+stride ≤ j*stride := by
    simpa [Nat.add_mul] using Nat.mul_le_mul_right stride (Nat.succ_le_of_lt h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hm := monotone _ _ h
    unfold vertexTreeBase; dsimp [stride] at hm; omega
  · have hm := monotone _ _ h
    unfold vertexTreeBase; dsimp [stride] at hm; omega

/-- Use the single-tree insertion postcondition to re-establish the
entire forest, including parent links of other edges at the same vertex. -/
private theorem IncidentForestInv.after_insert {n arena d u leaf : ℕ} {alive : ℕ → ℕ → Bool}
    {nm nm' : ℕ → ℕ} {rm rm' : ℕ → ℝ} (inv : IncidentForestInv n arena d alive nm rm)
    (hu : u < n) (lo : 2^d ≤ leaf) (hi : leaf < 2^d*2)
    (tree : ValidActiveTree rm' (vertexTreeBase arena d u) (Function.update (alive u) leaf true) d 1)
    (counts : rm' = addAlongRankPath rm (vertexTreeBase arena d u) 1 (heapUpdatePath leaf))
    (written : ∀ x ∈ heapUpdatePath leaf, nm' (vertexTreeBase arena d u+x) = x/2)
    (frame : ∀ j, (∀ x ∈ heapUpdatePath leaf, j ≠ vertexTreeBase arena d u+x) → nm' j = nm j) :
    IncidentForestInv n arena d (Function.update alive u (Function.update (alive u) leaf true)) nm' rm' := by
  have bounds (y) (hy : y ∈ heapUpdatePath leaf) := (heapUpdatePath_le hy).trans_lt hi
  constructor
  · intro v hv
    by_cases eq : v = u
    · subst v; simpa using tree
    · rw [Function.update_of_ne eq]
      apply ValidActiveTree.of_agree_below _ _ (inv.tree v hv)
      intro x hx
      rw [counts]
      exact addAlongRankPath_outside _ _ _ _ _ (fun y hy => vertexTreeBase_separate eq hx (bounds y hy))
  · intro v hv l hlo hhi active x hx
    by_cases ev : v = u
    · subst v
      by_cases hpath : x ∈ heapUpdatePath leaf
      · exact written _ hpath
      · have hl : l ≠ leaf := fun h => hpath (h ▸ hx)
        have active' : alive u l = true := by simpa [hl] using active
        rw [frame _ (by intro y hy he; exact hpath (Nat.add_left_cancel he ▸ hy))]
        exact inv.parents u hu l hlo hhi active' x hx
    · have active' : alive v l = true := by simpa [ev] using active
      rw [frame _ (fun y hy => vertexTreeBase_separate ev ((heapUpdatePath_le hx).trans_lt hhi) (bounds y hy))]
      exact inv.parents v hv l hlo hhi active' x hx

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem sparseTreeInsert_correct (s : ArithmeticState) (src dst leaf d : ℕ)
    (alive : ℕ → Bool) (hinactive : alive leaf = false)
    (hlo : 2^d ≤ leaf) (hhi : leaf < 2^d*2)
    (hv : ValidActiveTree s.rm dst alive d 1)
    (hpc : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0)
    (hs : s.nr 76 = src) (hd : s.nr 70 = dst)
    (hn : s.nr 71 = leaf) (hb : s.nr 75 = leaf)
    (hl : ∀ x ∈ heapUpdatePath leaf, s.nm (src+x) = x/2)
    (hsep : ∀ x ∈ heapUpdatePath leaf, ∀ y ∈ heapUpdatePath leaf, src+x ≠ dst+y) :
    let path := heapUpdatePath leaf
    let a := (arithmeticStep sparseTreeInsertKernel)^[12*path.length+4] s
    a.pc = 15 ∧ a.halted = false ∧
      a.rm = addAlongRankPath s.rm dst 1 path ∧
      ValidActiveTree a.rm dst (Function.update alive leaf true) d 1 ∧
      (∀ x ∈ path, a.nm (dst+x) = x/2) ∧
      ∀ i, (∀ x ∈ path, i ≠ dst+x) → a.nm i = s.nm i := by
  let k := 6*(heapUpdatePath leaf).length+1
  let v := (arithmeticStep copyParentPathKernel)^[k] s
  obtain ⟨hp,hhv,hr,_,hreg,hin,hout⟩ := copyParentPath_correct s src dst leaf hpc hh hz hs hd hn hl hsep
  change v.pc = 6 at hp
  change v.halted = false at hhv
  have first : (arithmeticStep sparseTreeInsertKernel)^[k] s = v := by
    have he := placed_arith_iterate [] copyParentPathKernel
      ([.natAdd 71 75 0,.realConst 70 1] ++ rankUpdateKernel.map (relocateArithmetic 8)) k s hhv
    simpa [placedArithBlock,sparseTreeInsertKernel,copyParentPathKernel,relocateArithmetic,
      arithmeticAt,List.append_assoc,v] using he
  have vz : v.nr 0 = 0 := (hreg 0 (by decide) (by decide) (by decide)).trans hz
  have vb : v.nr 75 = leaf := (hreg 75 (by decide) (by decide) (by decide)).trans hb
  have vd : v.nr 70 = dst := (hreg 70 (by decide) (by decide) (by decide)).trans hd
  let t := {v with pc := 0,nr := Function.update v.nr 71 leaf,rr := Function.update v.rr 70 1}
  have mid : (arithmeticStep sparseTreeInsertKernel)^[2] v = arithmeticAt 8 t := by
    simp [Function.iterate_succ_apply',sparseTreeInsertKernel,copyParentPathKernel,
      arithmeticStep,arithmeticAt,t,hhv,hp,vz,vb]
  have hpos : leaf ≠ 0 := by have := Nat.two_pow_pos d; omega
  have hne : heapUpdatePath leaf ≠ [] := by rw [heapUpdatePath,if_neg hpos]; simp
  obtain ⟨hpc2,hh2,hm2,hr2⟩ := rankUpdateKernel_correct t dst leaf 1 (heapUpdatePath leaf) hne
    rfl hhv (by simpa [t] using vd) (by simp [t]) (by simp [t])
    (heapUpdatePath_chain _ _ _ hin)
  have last := placed_arith_iterate (copyParentPathKernel ++ [.natAdd 71 75 0,.realConst 70 1])
    rankUpdateKernel [] k t hh2
  change (arithmeticStep sparseTreeInsertKernel)^[k] (arithmeticAt 8 t) = _ at last
  dsimp only
  rw [show 12*(heapUpdatePath leaf).length+4 = k+(2+k) by dsimp [k]; omega,
      Function.iterate_add_apply,Function.iterate_add_apply _ 2 k,first,mid,last]
  have hfinal : ((arithmeticStep rankUpdateKernel)^[k] t).rm =
      addAlongRankPath s.rm dst 1 (heapUpdatePath leaf) := by
    rw [hr2,show t.rm = s.rm from hr]
  refine ⟨congrArg (8+·) hpc2,hh2,hfinal,?_,?_,?_⟩
  · exact hfinal.symm ▸ heapTree_insert _ _ _ _ _ hinactive hlo hhi hv
  · intro x hx
    change ((arithmeticStep rankUpdateKernel)^[k] t).nm _ = _
    rw [hm2]; exact hin _ hx
  · intro i hi
    change ((arithmeticStep rankUpdateKernel)^[k] t).nm _ = _
    rw [hm2]; exact hout _ hi

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private def writesRankRegisters : ArithmeticInstruction → Bool
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ => decide (70 ≤ d ∧ d ≤ 76)
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ | .realDiv d _ _ | .realLoad d _ =>
    decide (d = 70 ∨ d = 71)
  | _ => true

private theorem sparse_register_frame (s : ArithmeticState) (k : ℕ) :
    let t := (arithmeticStep sparseTreeInsertKernel)^[k] s
    (∀ j, j < 70 ∨ 76 < j → t.nr j = s.nr j) ∧
    (∀ j, j ≠ 70 → j ≠ 71 → t.rr j = s.rr j) := by
  have one (a : ArithmeticState) :
      (∀ j, j < 70 ∨ 76 < j → (arithmeticStep sparseTreeInsertKernel a).nr j = a.nr j) ∧
      (∀ j, j ≠ 70 → j ≠ 71 → (arithmeticStep sparseTreeInsertKernel a).rr j = a.rr j) := by
    have ok : sparseTreeInsertKernel.all writesRankRegisters = true := rfl
    by_cases h : a.halted = true
    · simp [arithmeticStep,h]
    cases he : sparseTreeInsertKernel[a.pc]? with
    | none => simp [arithmeticStep,h,he]
    | some op =>
      have chk := List.all_eq_true.mp ok op (List.mem_of_getElem? he)
      cases op <;> simp [arithmeticStep,h,he,writesRankRegisters] at chk ⊢ <;>
        intros <;> apply Function.update_of_ne <;> omega
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ⟨fun j hj => ((ih _).1 _ hj).trans ((one _).1 _ hj),
      fun j h1 h2 => ((ih _).2 _ h1 h2).trans ((one _).2 _ h1 h2)⟩

private theorem insertDenseEndpoint_correct (fieldReg table index links dst vertex i d : ℕ)
    (s : ArithmeticState) (alive : ℕ → Bool)
    (hreg : fieldReg = 108 ∨ fieldReg = 109)
    (hp : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0)
    (hfield : s.nr fieldReg = table) (hi : s.nr 150 = i) (hwidth : s.nr 113 = 2^d)
    (hvtab : s.nr 120 = index) (hlinks : s.nr 118 = links)
    (hend : s.nm (table+i) = vertex) (hptr : s.nm (index+vertex) = dst)
    (hfit : i < 2^d) (hinactive : alive (2^d+i) = false) (ht : ValidActiveTree s.rm dst alive d 1)
    (hparents : ∀ j ∈ heapUpdatePath (2^d+i), s.nm (links+j) = j/2)
    (hsep : ∀ x ∈ heapUpdatePath (2^d+i), ∀ y ∈ heapUpdatePath (2^d+i), links+x ≠ dst+y) :
    let leaf := 2^d+i
    let path := heapUpdatePath leaf
    let k := 12*path.length+11
    let a := (arithmeticStep (insertDenseEndpointCode fieldReg))^[k] s
    k ≤ 12*(leaf.log2+1)+11 ∧ a.pc = 22 ∧ a.halted = false ∧
      (∀ j, j < 70 ∨ 76 < j → a.nr j = s.nr j) ∧
      (∀ j, j ≠ 70 → j ≠ 71 → a.rr j = s.rr j) ∧
      a.rm = addAlongRankPath s.rm dst 1 path ∧
      ValidActiveTree a.rm dst (Function.update alive leaf true) d 1 ∧
      (∀ x ∈ path, a.nm (dst+x) = x/2) ∧
      ∀ j, (∀ x ∈ path, j ≠ dst+x) → a.nm j = s.nm j := by
  let leaf := 2^d+i
  let a := {s with pc := 0,nr := Function.update (Function.update (Function.update
    (Function.update s.nr 75 leaf) 71 leaf) 76 links) 70 dst}
  have first : (arithmeticStep (insertDenseEndpointCode fieldReg))^[7] s = arithmeticAt 7 a := by
    rcases hreg with rfl|rfl <;>
      simp [Function.iterate_succ_apply',insertDenseEndpointCode,loadEndpointTree,placedArithBlock,
        arithmeticStep,arithmeticAt,hp,hh,hz,hfield,hi,hwidth,hvtab,hlinks,hend,hptr,a,leaf]
  have pres (j : ℕ) (hj : j < 70 ∨ 76 < j) : a.nr j = s.nr j := by
    simp [a,Function.update_of_ne (show j ≠ 70 by omega),Function.update_of_ne (show j ≠ 76 by omega),
      Function.update_of_ne (show j ≠ 71 by omega),Function.update_of_ne (show j ≠ 75 by omega)]
  obtain ⟨pc,hr,rm,valid,inside,outside⟩ := sparseTreeInsert_correct a links dst leaf d alive hinactive
    (by dsimp [leaf]; omega) (by dsimp [leaf]; omega) ht rfl hh ((pres 0 (by decide)).trans hz)
    (by simp [a]) (by simp [a]) (by simp [a]) (by simp [a]) hparents hsep
  let k := 12*(heapUpdatePath leaf).length+4
  have last := placed_arith_iterate (loadEndpointTree fieldReg) sparseTreeInsertKernel [] k a hr
  change (arithmeticStep (insertDenseEndpointCode fieldReg))^[k] (arithmeticAt 7 a) = _ at last
  have frame := sparse_register_frame a k
  dsimp only
  change 12*(heapUpdatePath leaf).length+11 ≤ 12*(leaf.log2+1)+11 ∧ _
  refine ⟨by have := heapUpdatePath_length leaf; omega,?_⟩
  rw [show 12*(heapUpdatePath (2^d+i)).length+11 = k+7 by dsimp [k,leaf] <;> omega,
    Function.iterate_add_apply,first,last]
  exact ⟨congrArg (7+·) pc,hr,fun j hj => (frame.1 j hj).trans (pres _ hj),frame.2,rm,valid,inside,outside⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Insert one endpoint from its packed input table, preserving all other
trees and all memory preceding the tree arena. -/
private theorem insertDenseEndpoint_forest (fieldReg n arena d u i table index links : ℕ)
    (s : ArithmeticState) (alive : ℕ → ℕ → Bool)
    (inv : IncidentForestInv n arena d alive s.nm s.rm)
    (hreg : fieldReg = 108 ∨ fieldReg = 109) (hu : u < n) (hi : i < 2^d)
    (hnew : alive u (2^d+i) = false) (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (hf : s.nr fieldReg = table) (hidx : s.nr 150 = i)
    (hl : s.nr 113 = 2^d) (ha : s.nr 120 = index) (hs : s.nr 118 = links)
    (he : s.nm (table+i) = u) (hptr : s.nm (index+u) = vertexTreeBase arena d u)
    (hparents : ∀ x < 2^d*2, s.nm (links+x) = x/2) (hsep : links+2^d*2 ≤ arena) :
    let leaf := 2^d+i
    let k := 12*(heapUpdatePath leaf).length+11
    let a := (arithmeticStep (insertDenseEndpointCode fieldReg))^[k] s
    k ≤ 12*(leaf.log2+1)+11 ∧ a.pc = 22 ∧ a.halted = false ∧
      IncidentForestInv n arena d (Function.update alive u (Function.update (alive u) leaf true)) a.nm a.rm ∧
      (∀ j, j < 70 ∨ 76 < j → a.nr j = s.nr j) ∧
      (∀ j, j ≠ 70 → j ≠ 71 → a.rr j = s.rr j) ∧
      ∀ j, (j < arena ∨ arena+n*(2^d*2) ≤ j) → a.nm j = s.nm j ∧ a.rm j = s.rm j := by
  let leaf := 2^d+i
  have bounds (x) (hx : x ∈ heapUpdatePath leaf) : x < 2^d*2 := by
    have h := heapUpdatePath_le hx; dsimp [leaf] at h; omega
  have upper : vertexTreeBase arena d u + 2^d*2 ≤ arena+n*(2^d*2) := by
    unfold vertexTreeBase
    have h := Nat.mul_le_mul_right (2^d*2) (Nat.succ_le_of_lt hu)
    rw [Nat.succ_mul] at h; omega
  have lower : arena ≤ vertexTreeBase arena d u := by unfold vertexTreeBase; omega
  have sep (x) (hx : x ∈ heapUpdatePath leaf) (y : ℕ) :
      links+x ≠ vertexTreeBase arena d u+y := by have := bounds x hx; omega
  obtain ⟨cost,pc,hr,nregs,rregs,counts,tree,parents,frame⟩ :=
    insertDenseEndpoint_correct fieldReg table index links (vertexTreeBase arena d u) u i d s (alive u)
      hreg hp hh hz hf hidx hl ha hs he hptr hi hnew (inv.tree u hu)
      (fun x hx => hparents x (bounds x hx)) (fun x hx y _ => sep x hx y)
  refine ⟨cost,pc,hr,inv.after_insert hu (by omega) (by omega)
    tree counts parents frame,nregs,rregs,?_⟩
  intro j hj
  have away (x) (hx : x ∈ heapUpdatePath leaf) : j ≠ vertexTreeBase arena d u+x := by
    have := bounds x hx; omega
  exact ⟨frame j away, (congrFun counts j).trans (addAlongRankPath_outside _ _ _ _ _ away)⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem insertEdgeTrees_correct (n arena d i ut vt index links : ℕ) (G : Graph)
    (s : ArithmeticState) (live : ℕ → Bool) (hg : ValidGraph n G) (hi : i < G.length)
    (cap : G.length ≤ 2^d) (off : live i = false)
    (inv : IncidentForestInv n arena d (incidentForestMask G d live) s.nm s.rm)
    (hp : s.pc = 0) (hh : s.halted = false) (hz : s.nr 0 = 0)
    (hidx : s.nr 150 = i) (hl : s.nr 113 = 2^d) (ha : s.nr 120 = index) (hs : s.nr 118 = links)
    (hU : s.nr 108 = ut) (hV : s.nr 109 = vt)
    (hu : s.nm (ut+i) = G[i].u) (hv : s.nm (vt+i) = G[i].v) (hvt : vt+i < arena)
    (ptr : ∀ v < n, s.nm (index+v) = vertexTreeBase arena d v) (hptr : index+n ≤ arena)
    (parents : ∀ x < 2^d*2, s.nm (links+x) = x/2) (sep : links+2^d*2 ≤ arena) :
    let leaf := 2^d+i
    let k := 12*(heapUpdatePath leaf).length+11
    let t := (arithmeticStep insertEdgeTreesCode)^[k+k] s
    t.pc = 44 ∧ t.halted = false ∧
      IncidentForestInv n arena d (incidentForestMask G d (Function.update live i true)) t.nm t.rm ∧
      (∀ j, j < 70 ∨ 76 < j → t.nr j = s.nr j) ∧
      (∀ j, j ≠ 70 → j ≠ 71 → t.rr j = s.rr j) ∧
      ∀ j, (j < arena ∨ arena+n*(2^d*2) ≤ j) → t.nm j = s.nm j ∧ t.rm j = s.rm j := by
  let leaf := 2^d+i
  let k := 12*(heapUpdatePath leaf).length+11
  let mask := incidentForestMask G d live
  let u := G[i].u
  let v := G[i].v
  let mask1 := Function.update mask u (Function.update (mask u) leaf true)
  have g := hg.2 _ (List.getElem_mem hi)
  have uv : u ≠ v := g.2.2.1
  have empty (j) : mask j leaf = false := by simp [mask,incidentForestMask,leaf,off]
  obtain ⟨_,pc1,hr1,inv1,nr1,rr1,frame1⟩ :=
    insertDenseEndpoint_forest 108 n arena d u i ut index links s mask inv (Or.inl rfl) g.1
      (hi.trans_le cap) (empty _) hp hh hz hU hidx hl ha hs hu (ptr _ g.1) parents sep
  let mid := (arithmeticStep (insertDenseEndpointCode 108))^[k] s
  change mid.pc = 22 at pc1
  change IncidentForestInv n arena d mask1 mid.nm mid.rm at inv1
  let a := {mid with pc := 0}
  have hvreg (j : ℕ) (hj : j < 70 ∨ 76 < j) : a.nr j = s.nr j := nr1 j hj
  have empty' : mask1 v leaf = false := by simpa [mask1,Ne.symm uv] using empty v
  obtain ⟨_,pc2,hr2,inv2,nr2,rr2,frame2⟩ :=
    insertDenseEndpoint_forest 109 n arena d v i vt index links a mask1 inv1 (Or.inr rfl) g.2.1
      (hi.trans_le cap) empty' rfl hr1 ((hvreg _ (by decide)).trans hz)
      ((hvreg _ (by decide)).trans hV) ((hvreg _ (by decide)).trans hidx) ((hvreg _ (by decide)).trans hl)
      ((hvreg _ (by decide)).trans ha) ((hvreg _ (by decide)).trans hs) ((frame1 _ (.inl hvt)).1.trans hv)
      ((frame1 _ (.inl (by have : v < n := g.2.1; omega))).1.trans (ptr _ g.2.1))
      (fun j hj => ((frame1 _ (.inl (by omega))).1).trans (parents j hj)) sep
  have eq0 : (insertDenseEndpointCode 108).map (relocateArithmetic 0) = insertDenseEndpointCode 108 := rfl
  have first := placed_arith_iterate [] (insertDenseEndpointCode 108)
    ((insertDenseEndpointCode 109).map (relocateArithmetic 22)) k s hr1
  have first' : (arithmeticStep insertEdgeTreesCode)^[k] s = mid := by
    simpa [placedArithBlock,insertEdgeTreesCode,eq0,mid,arithmeticAt,show (insertDenseEndpointCode 108).length = 22 from rfl] using first
  have last := placed_arith_iterate (insertDenseEndpointCode 108) (insertDenseEndpointCode 109) [] k a hr2
  have start : arithmeticAt (insertDenseEndpointCode 108).length a = mid := by
    simp [arithmeticAt,a,show (insertDenseEndpointCode 108).length = 22 from rfl,←pc1]
  rw [start] at last
  dsimp only
  change ((arithmeticStep insertEdgeTreesCode)^[k+k] s).pc = 44 ∧ _
  rw [Function.iterate_add_apply,first']
  change (arithmeticStep insertEdgeTreesCode)^[k] mid = _ at last
  rw [last]
  have masks : incidentForestMask G d (Function.update live i true) =
      Function.update mask1 v (Function.update (mask1 v) leaf true) := by
    rw [incidentForestMask_update G d i hi live true uv]
    simp [mask1,Ne.symm uv,v,u,mask,leaf,show G[i].v ≠ G[i].u from Ne.symm uv]
  refine ⟨congrArg (22+·) pc2,hr2,masks.symm ▸ inv2,fun j h => (nr2 j h).trans (nr1 j h),
    fun j a b => (rr2 j a b).trans (rr1 j a b),?_⟩
  intro j hj
  exact ⟨(frame2 j hj).1.trans (frame1 j hj).1,(frame2 j hj).2.trans (frame1 j hj).2⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Enter at the loop test with the current dense edge index. Each iteration
calls the verified endpoint pair and leaves the immutable lookup tables
and all sampled output memory outside the tree arena unchanged. -/
private theorem buildForest_correct (n arena d ut vt index links : ℕ) (G : Graph)
    (hg : ValidGraph n G) (cap : G.length ≤ 2^d)
    (tabU : ut+G.length ≤ arena) (tabV : vt+G.length ≤ arena) (indexBound : index+n ≤ arena)
    (sep : links+2^d*2 ≤ arena) (rem i : ℕ) (s : ArithmeticState)
    (hlen : i+rem = G.length) (hp : s.pc = 45) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (hone : s.nr 133 = 1) (hidx : s.nr 150 = i)
    (hG : s.nr 112 = G.length) (hl : s.nr 113 = 2^d) (ha : s.nr 120 = index)
    (hs : s.nr 118 = links) (hU : s.nr 108 = ut) (hV : s.nr 109 = vt)
    (htables : ∀ j (hj : j < G.length), s.nm (ut+j) = G[j].u ∧ s.nm (vt+j) = G[j].v)
    (ptr : ∀ v < n, s.nm (index+v) = vertexTreeBase arena d v)
    (parents : ∀ x < 2^d*2, s.nm (links+x) = x/2)
    (inv : IncidentForestInv n arena d (incidentForestMask G d (fun j => decide (j < i))) s.nm s.rm) :
    ∃ k ≤ (24*(d+1)+24)*rem+1, let t := (arithmeticStep buildForestCode)^[k] s
      t.pc = 46 ∧ t.halted = false ∧
      IncidentForestInv n arena d (incidentForestMask G d (fun j => decide (j < G.length))) t.nm t.rm ∧
      (∀ j, (j < 70 ∨ 76 < j) → j ≠ 150 → t.nr j = s.nr j) ∧
      (∀ j, j ≠ 70 → j ≠ 71 → t.rr j = s.rr j) ∧
      ∀ j, (j < arena ∨ arena+n*(2^d*2) ≤ j) → t.nm j = s.nm j ∧ t.rm j = s.rm j := by
  have f44 : buildForestCode[44]? = some (.natAdd 150 150 133) := rfl
  have f45 : buildForestCode[45]? = some (.natBranch 112 150 46 0) := rfl
  induction rem generalizing i s with
  | zero =>
    have eq : i = G.length := by omega
    refine ⟨1,by omega,?_⟩
    simp [arithmeticStep,hp,hh,f45,hidx,hG,eq]
    simpa [eq] using inv
  | succ rem ih =>
    have il : i < G.length := by omega
    let leaf := 2^d+i
    let k := 12*(heapUpdatePath leaf).length+11
    let a := {s with pc := 0}
    have enter : arithmeticStep buildForestCode s = a := by simp [arithmeticStep,hh,hp,f45,hG,hidx,il.not_ge,a]
    obtain ⟨pc,hr,forest,regs,reals,frames⟩ :=
      insertEdgeTrees_correct n arena d i ut vt index links G a (fun j => decide (j < i))
        hg il cap (by simp) inv rfl hh hz hidx hl ha hs hU hV (htables i il).1 (htables i il).2
        (by omega) ptr indexBound parents sep
    let v := (arithmeticStep insertEdgeTreesCode)^[k+k] a
    change v.pc = 44 at pc
    change v.halted = false at hr
    have mapeq : insertEdgeTreesCode.map (relocateArithmetic 0) = insertEdgeTreesCode := rfl
    have trace := placed_arith_iterate [] insertEdgeTreesCode forestLoopTail (k+k) a hr
    have body : (arithmeticStep buildForestCode)^[k+k] a = v := by
      simpa [placedArithBlock,buildForestCode,mapeq,arithmeticAt,v] using trace
    have vi : v.nr 150 = i := (regs 150 (by decide)).trans hidx
    have v1 : v.nr 133 = 1 := (regs 133 (by decide)).trans hone
    let u := {v with pc := 45,nr := Function.update v.nr 150 (i+1)}
    have inc : arithmeticStep buildForestCode v = u := by simp [arithmeticStep,f44,hr,pc,u,vi,v1]
    have reg (j) (hl : j < 70 ∨ 76 < j) (hne : j ≠ 150) : u.nr j = s.nr j := by
      change Function.update v.nr 150 (i+1) j = _
      rw [Function.update_of_ne hne]; exact regs j hl
    have live : Function.update (fun j => decide (j < i)) i true = (fun j => decide (j < i+1)) := by
      funext j
      by_cases h : j = i
      · simp [h]
      · rw [Function.update_of_ne h]; simp [show j < i ↔ j < i + 1 by omega]
    rw [live] at forest
    have fr (j) (hj : j < arena) : u.nm j = s.nm j := (frames j (.inl hj)).1
    obtain ⟨l,hcost,pc',hr',forest',regs',reals',frames'⟩ := ih (i+1) u (by omega) rfl hr
      ((reg 0 (by decide) (by decide)).trans hz) ((reg _ (by decide) (by decide)).trans hone) (by simp [u])
      ((reg _ (by decide) (by decide)).trans hG) ((reg _ (by decide) (by decide)).trans hl)
      ((reg _ (by decide) (by decide)).trans ha) ((reg _ (by decide) (by decide)).trans hs)
      ((reg _ (by decide) (by decide)).trans hU) ((reg _ (by decide) (by decide)).trans hV)
      (fun j hj => ⟨(fr _ (by omega)).trans (htables j hj).1,(fr _ (by omega)).trans (htables j hj).2⟩)
      (fun j hj => (fr _ (by omega)).trans (ptr j hj)) (fun j hj => (fr _ (by omega)).trans (parents j hj)) forest
    have hhL : leaf.log2 ≤ d := by
      have pow := Nat.two_pow_pos d
      have leafpos : 0 < leaf := by dsimp [leaf]; omega
      have bound := Nat.log2_self_le leafpos.ne'
      by_contra! neg
      have big := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ leaf.log2 by omega)
      have hlt : leaf < 2^(d+1) := by dsimp [leaf]; rw [pow_succ]; omega
      omega
    have kc : k ≤ 12*(d+1)+11 := by have := heapUpdatePath_length leaf; dsimp [k]; omega
    refine ⟨l+(1+((k+k)+1)),by rw [Nat.mul_succ]; omega,?_⟩
    dsimp only
    rw [Function.iterate_add_apply,Function.iterate_add_apply _ 1,Function.iterate_add_apply _ (k+k) 1,
      Function.iterate_one,enter,body,inc]
    exact ⟨pc',hr',forest',fun j a b => (regs' j a b).trans (reg _ a b),
      fun j a b => (reals' j a b).trans (reals j a b),
      fun j hj => ⟨(frames' j hj).1.trans (frames j hj).1,(frames' j hj).2.trans (frames j hj).2⟩⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem buildForestEntry_correct (n arena d ut vt index links : ℕ) (G : Graph)
    (hg : ValidGraph n G) (cap : G.length ≤ 2^d)
    (tabU : ut + G.length ≤ arena) (tabV : vt + G.length ≤ arena) (indexBound : index + n ≤ arena)
    (sep : links + 2^d * 2 ≤ arena) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false)
    (hz : s.nr 0 = 0) (hone : s.nr 133 = 1)
    (hG : s.nr 112 = G.length) (hl : s.nr 113 = 2^d) (ha : s.nr 120 = index)
    (hs : s.nr 118 = links) (hU : s.nr 108 = ut) (hV : s.nr 109 = vt)
    (htables : ∀ j (hj : j < G.length), s.nm (ut + j) = G[j].u ∧ s.nm (vt + j) = G[j].v)
    (ptr : ∀ v < n, s.nm (index + v) = vertexTreeBase arena d v)
    (parents : ∀ x < 2^d * 2, s.nm (links + x) = x / 2)
    (hzero : ∀ j, arena ≤ j → s.rm j = 0) :
    ∃ k ≤ (24 * (d + 1) + 24) * G.length + 3,
      let t := (arithmeticStep buildForestEntry)^[k] s
      t.pc = 48 ∧ t.halted = false ∧
      IncidentForestInv n arena d (incidentForestMask G d (fun j => decide (j < G.length))) t.nm t.rm ∧
      (∀ j, (j < 70 ∨ 76 < j) → j ≠ 150 → t.nr j = s.nr j) ∧
      (∀ j, j ≠ 70 → j ≠ 71 → t.rr j = s.rr j) ∧
      ∀ j, (j < arena ∨ arena + n * (2^d * 2) ≤ j) → t.nm j = s.nm j ∧ t.rm j = s.rm j := by
  let a := {s with pc := 45, nr := Function.update s.nr 150 0}
  have first : (arithmeticStep buildForestEntry)^[2] s = arithmeticAt 2 a := by
    simp [buildForestEntry, placedArithBlock, buildForestSetup, Function.iterate_succ_apply',
      arithmeticStep, hp, hh, a, arithmeticAt]
  have rega (j : ℕ) (hne : j ≠ 150) : a.nr j = s.nr j := by simp [a, hne]
  have emptyInv : IncidentForestInv n arena d (incidentForestMask G d (fun j => decide (j < 0))) a.nm a.rm := by
    have hmask : incidentForestMask G d (fun j => decide (j < 0)) = fun _ _ => false := by
      simpa using incidentForestMask_empty G d
    rw [hmask]
    exact incidentForest_empty n arena d a.nm a.rm hzero
  obtain ⟨k, hk, pc, hr, inv, regs, reals, frames⟩ :=
    buildForest_correct n arena d ut vt index links G hg cap tabU tabV indexBound sep
      G.length 0 a (Nat.zero_add _) rfl hh ((rega 0 (by decide)).trans hz)
      ((rega 133 (by decide)).trans hone) (by simp [a]) ((rega 112 (by decide)).trans hG)
      ((rega 113 (by decide)).trans hl) ((rega 120 (by decide)).trans ha)
      ((rega 118 (by decide)).trans hs) ((rega 108 (by decide)).trans hU)
      ((rega 109 (by decide)).trans hV) htables ptr parents emptyInv
  have second := placed_arith_iterate buildForestSetup buildForestCode [] k a hr
  change (arithmeticStep buildForestEntry)^[k] (arithmeticAt 2 a) = _ at second
  refine ⟨k + 2, by omega, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply, first, second]
  exact ⟨congrArg (2 + ·) pc, hr, inv,
    fun j hj hne => (regs j hj hne).trans (rega j hne), reals, frames⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapNode_zero (n width : ℕ) (score : Fin n → ℝ) :
    heapNodeVal n width score 0 = 0 ∧ heapNodeWin n width score 0 = 0 := by
  constructor
  · rw [heapNodeVal]; simp
  · rw [heapNodeWin]; simp

private theorem heapNode_leaf {n width v : ℕ} (score : Fin n → ℝ) (hv : v < width) :
    heapNodeVal n width score (width + v) = (if h : v < n then score ⟨v, h⟩ else -1) ∧
    heapNodeWin n width score (width + v) = (if v < n then v else 0) := by
  have hnot0 : ¬ (width + v = 0 ∨ 2 * width ≤ width + v) := by omega
  have hle : width ≤ width + v := by omega
  constructor
  · rw [heapNodeVal, dif_neg hnot0, dif_pos hle, Nat.add_sub_cancel_left]
  · rw [heapNodeWin, dif_neg hnot0, dif_pos hle, Nat.add_sub_cancel_left]
    dsimp only; split_ifs <;> rfl

private theorem heapNode_internal {n width : ℕ} (score : Fin n → ℝ) {node : ℕ}
    (h1 : 1 ≤ node) (h2 : node < width) :
    heapNodeVal n width score node =
      max (heapNodeVal n width score (2 * node)) (heapNodeVal n width score (2 * node + 1)) ∧
    heapNodeWin n width score node =
      (if heapNodeVal n width score (2 * node + 1) ≤ heapNodeVal n width score (2 * node)
       then heapNodeWin n width score (2 * node)
       else heapNodeWin n width score (2 * node + 1)) := by
  have hnot0 : ¬ (node = 0 ∨ 2 * width ≤ node) := by omega
  have hnotl : ¬ width ≤ node := by omega
  constructor
  · rw [heapNodeVal]; simp [hnot0, hnotl]
  · rw [heapNodeWin]; simp [hnot0, hnotl]

private theorem counterSummaryKernel_regs (s : ArithmeticState)
    (hpc : s.pc = 0) (hhalt : s.halted = false) :
    let ans := (arithmeticStep counterSummaryKernel)^[7] s
    (∀ r, r ≠ 80 → r ≠ 81 → r ≠ 83 → ans.nr r = s.nr r) ∧
      (∀ r, r ≠ 80 → r ≠ 81 → ans.rr r = s.rr r) := by
  classical
  by_cases h : s.rm (s.nr 81) ≤ s.rm (s.nr 80)
  · simp [Function.iterate_succ_apply', arithmeticStep, counterSummaryKernel, hpc, hhalt, h]
    exact ⟨fun r a b c => by simp [a, b, c], fun r a b => by simp [a, b]⟩
  · simp [Function.iterate_succ_apply', arithmeticStep, counterSummaryKernel, hpc, hhalt, h]
    exact ⟨fun r a b c => by simp [a, b, c], fun r a b => by simp [a, b]⟩

private theorem heapBottomUp_loop {n : ℕ} (s : ArithmeticState) (base width rem : ℕ)
    (score : Fin n → ℝ)
    (hle : rem < width) (hp : s.pc = 2) (hh : s.halted = false)
    (h86 : s.nr 86 = base) (h85 : s.nr 85 = rem) (h87 : s.nr 87 = 0) (h89 : s.nr 89 = 1)
    (hinv : ∀ j < 2 * width, rem < j → s.rm (base + j) = heapNodeVal n width score j ∧
      s.nm (base + j) = heapNodeWin n width score j)
    (h0 : s.rm (base + 0) = 0 ∧ s.nm (base + 0) = 0) :
    let t := (arithmeticStep heapBottomUpCode)^[14 * rem + 1] s
    t.pc = 20 ∧ t.halted = false ∧ MaxHeapInv n width base score t.nm t.rm ∧
      (∀ r, r < 80 ∨ 89 < r → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base + 1 ∨ base + (rem + 1) ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  induction rem generalizing s with
  | zero =>
    have h1 : (arithmeticStep heapBottomUpCode)^[1] s = {s with pc := 20} := by
      simp [arithmeticStep, heapBottomUpCode, hp, hh, h85, h87]
    rw [show 14 * 0 + 1 = 1 from rfl, h1]
    refine ⟨rfl, hh, ?_, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    intro j hj
    by_cases hj0 : j = 0
    · subst j; simpa [heapNode_zero] using h0
    · exact hinv j hj (by omega)
  | succ rem ih =>
    have hgt : ¬ s.nr 85 ≤ s.nr 87 := by rw [h85, h87]; omega
    let pre := {s with
      pc := 7
      nr := Function.update (Function.update (Function.update (Function.update s.nr
        82 (base + (rem + 1))) 88 ((rem + 1) + (rem + 1))) 80 (base + ((rem + 1) + (rem + 1))))
        81 (base + ((rem + 1) + (rem + 1)) + 1)}
    have hpre : (arithmeticStep heapBottomUpCode)^[5] s = pre := by
      have f2 : heapBottomUpCode[2]? = some (.natBranch 85 87 20 3) := rfl
      have f3 : heapBottomUpCode[3]? = some (.natAdd 82 86 85) := rfl
      have f4 : heapBottomUpCode[4]? = some (.natAdd 88 85 85) := rfl
      have f5 : heapBottomUpCode[5]? = some (.natAdd 80 86 88) := rfl
      have f6 : heapBottomUpCode[6]? = some (.natAdd 81 80 89) := rfl
      have hgt' : ¬ rem + 1 ≤ 0 := by omega
      simp [Function.iterate_succ_apply', arithmeticStep, f2, f3, f4, f5, f6,
        hp, hh, h87, h86, h85, h89, hgt', pre]
    let mid := {pre with pc := 0}
    have hcs := counterSummaryKernel_correct mid rfl hh
    have hcr := counterSummaryKernel_regs mid rfl hh
    set c := (arithmeticStep counterSummaryKernel)^[7] mid
    have hpl : (arithmeticStep heapBottomUpCode)^[7] pre = arithmeticAt 7 c := by
      have lay : placedArithBlock (heapBottomUpCode.take 7) counterSummaryKernel
          [.natSub 85 85 89, .jump 2] = heapBottomUpCode := rfl
      have h7 : (heapBottomUpCode.take 7).length = 7 := rfl
      have hstart : arithmeticAt 7 mid = pre := rfl
      have it := placed_arith_iterate (heapBottomUpCode.take 7) counterSummaryKernel
        [.natSub 85 85 89, .jump 2] 7 mid hcs.2.1
      rw [lay, h7, hstart] at it
      exact it
    have hcp : c.pc = 11 := hcs.1
    have hch : c.halted = false := hcs.2.1
    have hpre_nr : ∀ r, r ≠ 80 → r ≠ 81 → r ≠ 82 → r ≠ 88 → pre.nr r = s.nr r := by
      intro r a b d e; simp [pre, a, b, d, e]
    have hcnr : ∀ r, r < 80 ∨ 89 < r → c.nr r = s.nr r := fun r hr =>
      (hcr.1 r (by omega) (by omega) (by omega)).trans (hpre_nr r (by omega) (by omega) (by omega) (by omega))
    have hcrr : ∀ r, r ≠ 80 → r ≠ 81 → c.rr r = s.rr r := hcr.2
    have hcrm : c.rm = Function.update pre.rm (base + (rem + 1))
        (max (pre.rm (base + ((rem + 1) + (rem + 1)))) (pre.rm (base + ((rem + 1) + (rem + 1)) + 1))) := by
      simpa [mid, pre] using hcs.2.2.1
    have hcnm : c.nm = Function.update pre.nm (base + (rem + 1))
        (pre.nm (if pre.rm (base + ((rem + 1) + (rem + 1)) + 1) ≤ pre.rm (base + ((rem + 1) + (rem + 1)))
          then base + ((rem + 1) + (rem + 1)) else base + ((rem + 1) + (rem + 1)) + 1)) := by
      simpa [mid, pre] using hcs.2.2.2
    let nxt := {arithmeticAt 7 c with pc := 2, nr := Function.update (arithmeticAt 7 c).nr 85 rem}
    have hpost : (arithmeticStep heapBottomUpCode)^[2] (arithmeticAt 7 c) = nxt := by
      have c85 : (arithmeticAt 7 c).nr 85 = rem + 1 := by
        change c.nr 85 = rem + 1
        exact (hcr.1 85 (by decide) (by decide) (by decide)).trans
          ((hpre_nr 85 (by decide) (by decide) (by decide) (by decide)).trans h85)
      have c89 : (arithmeticAt 7 c).nr 89 = 1 := by
        change c.nr 89 = 1
        exact (hcr.1 89 (by decide) (by decide) (by decide)).trans
          ((hpre_nr 89 (by decide) (by decide) (by decide) (by decide)).trans h89)
      have cpc : (arithmeticAt 7 c).pc = 18 := by simp [arithmeticAt, hcp]
      have chh : (arithmeticAt 7 c).halted = false := hch
      have f18 : heapBottomUpCode[18]? = some (.natSub 85 85 89) := rfl
      have f19 : heapBottomUpCode[19]? = some (.jump 2) := rfl
      simp [Function.iterate_succ_apply', arithmeticStep, f18, f19, cpc, chh, c85, c89, nxt]
    have hstep14 : (arithmeticStep heapBottomUpCode)^[14] s = nxt := by
      rw [show (14 : ℕ) = 2 + (7 + 5) by rfl, Function.iterate_add_apply,
        Function.iterate_add_apply _ 7 5, hpre, hpl, hpost]
    have hnode_val : nxt.rm (base + (rem + 1)) = heapNodeVal n width score (rem + 1) ∧
        nxt.nm (base + (rem + 1)) = heapNodeWin n width score (rem + 1) := by
      have hl := hinv ((rem + 1) + (rem + 1)) (by omega) (by omega)
      have hr' := hinv ((rem + 1) + (rem + 1) + 1) (by omega) (by omega)
      have hint := heapNode_internal score (node := rem + 1) (by omega) hle
      have hrmL : pre.rm (base + ((rem + 1) + (rem + 1))) = heapNodeVal n width score (2 * (rem + 1)) := by
        simpa [pre, two_mul] using hl.1
      have hnmL : pre.nm (base + ((rem + 1) + (rem + 1))) = heapNodeWin n width score (2 * (rem + 1)) := by
        simpa [pre, two_mul] using hl.2
      have hrmR : pre.rm (base + ((rem + 1) + (rem + 1)) + 1) = heapNodeVal n width score (2 * (rem + 1) + 1) := by
        simpa [pre, two_mul, Nat.add_assoc] using hr'.1
      have hnmR : pre.nm (base + ((rem + 1) + (rem + 1)) + 1) = heapNodeWin n width score (2 * (rem + 1) + 1) := by
        simpa [pre, two_mul, Nat.add_assoc] using hr'.2
      have hnxrm : nxt.rm = c.rm := rfl
      have hnxnm : nxt.nm = c.nm := rfl
      rw [hnxrm, hnxnm, hcrm, hcnm, Function.update_self, Function.update_self, hrmL, hrmR, hint.1, hint.2]
      refine ⟨rfl, ?_⟩
      split_ifs <;> [exact hnmL; exact hnmR]
    have hframe14 : ∀ addr, addr ≠ base + (rem + 1) → nxt.nm addr = s.nm addr ∧ nxt.rm addr = s.rm addr := by
      intro addr hne
      have hn1 : nxt.nm addr = c.nm addr := rfl
      have hr1' : nxt.rm addr = c.rm addr := rfl
      rw [hn1, hr1', hcnm, hcrm]
      simp [pre, hne]
    have hnx86 : nxt.nr 86 = base :=
      (hcr.1 86 (by decide) (by decide) (by decide)).trans
        ((hpre_nr 86 (by decide) (by decide) (by decide) (by decide)).trans h86)
    have hnx87 : nxt.nr 87 = 0 :=
      (hcr.1 87 (by decide) (by decide) (by decide)).trans
        ((hpre_nr 87 (by decide) (by decide) (by decide) (by decide)).trans h87)
    have hnx89 : nxt.nr 89 = 1 :=
      (hcr.1 89 (by decide) (by decide) (by decide)).trans
        ((hpre_nr 89 (by decide) (by decide) (by decide) (by decide)).trans h89)
    have hrec := ih nxt (by omega) rfl hch hnx86 (by simp [nxt]) hnx87 hnx89
      (fun j hj1 hj2 => by
        by_cases hj : j = rem + 1
        · subst j; exact hnode_val
        · have hf := hframe14 (base + j) (by omega)
          rw [hf.1, hf.2]; exact hinv j hj1 (by omega))
      (by have hf := hframe14 (base + 0) (by omega); rw [hf.1, hf.2]; exact h0)
    dsimp only
    rw [show 14 * (rem + 1) + 1 = (14 * rem + 1) + 14 by omega, Function.iterate_add_apply, hstep14]
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_, ?_⟩
    · intro r hr
      exact (hrec.2.2.2.1 r hr).trans (by
        change (Function.update c.nr 85 rem) r = s.nr r
        rw [Function.update_of_ne (by omega)]
        exact hcnr r hr)
    · intro r hr0 hr1
      exact (hrec.2.2.2.2.1 r hr0 hr1).trans (hcrr r hr0 hr1)
    · intro addr ha
      rcases ha with ha | ha
      · have hr := hrec.2.2.2.2.2 addr (Or.inl ha)
        have hf := hframe14 addr (by omega)
        exact ⟨hr.1.trans hf.1, hr.2.trans hf.2⟩
      · have hr := hrec.2.2.2.2.2 addr (Or.inr (by omega))
        have hf := hframe14 addr (by omega)
        exact ⟨hr.1.trans hf.1, hr.2.trans hf.2⟩

private theorem heapBottomUpCode_correct {n : ℕ} (s : ArithmeticState) (base width : ℕ)
    (score : Fin n → ℝ)
    (hwpos : 0 < width) (hp : s.pc = 0) (hh : s.halted = false)
    (h86 : s.nr 86 = base) (h85 : s.nr 85 = width - 1)
    (hleaves : ∀ v < width, s.rm (base + (width + v)) = (if h : v < n then score ⟨v, h⟩ else -1) ∧
      s.nm (base + (width + v)) = (if v < n then v else 0))
    (h0 : s.rm (base + 0) = 0 ∧ s.nm (base + 0) = 0) :
    let t := (arithmeticStep heapBottomUpCode)^[14 * (width - 1) + 3] s
    t.pc = 20 ∧ t.halted = false ∧ MaxHeapInv n width base score t.nm t.rm ∧
      (∀ r, r < 80 ∨ 89 < r → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base + 1 ∨ base + width ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  let a := {s with pc := 2, nr := Function.update (Function.update s.nr 87 0) 89 1}
  have hpre : (arithmeticStep heapBottomUpCode)^[2] s = a := by
    simp [Function.iterate_succ_apply', arithmeticStep, heapBottomUpCode, hp, hh, a]
  have hloop := heapBottomUp_loop a base width (width - 1) score (by omega) rfl hh
    (by simp [a, h86]) (by simp [a, h85]) (by simp [a]) (by simp [a])
    (fun j hj1 hj2 => by
      have hv : j - width < width := by omega
      have hjw : j = width + (j - width) := by omega
      have hlw := heapNode_leaf score hv
      rw [← hjw] at hlw
      rw [hlw.1, hlw.2]
      simpa [a, ← hjw] using hleaves (j - width) hv)
    (by simpa [a] using h0)
  dsimp only
  rw [show 14 * (width - 1) + 3 = (14 * (width - 1) + 1) + 2 by omega, Function.iterate_add_apply, hpre]
  refine ⟨hloop.1, hloop.2.1, hloop.2.2.1, ?_, hloop.2.2.2.2.1, ?_⟩
  · intro r hr
    exact (hloop.2.2.2.1 r hr).trans (by simp [a, show r ≠ 87 by omega, show r ≠ 89 by omega])
  · intro addr ha
    exact hloop.2.2.2.2.2 addr (by omega)

private theorem counterLeaves_loop (s : ArithmeticState) (base width n start rem : ℕ)
    (hc : start + rem = width) (hp : s.pc = 5) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h133 : s.nr 133 = 1) (h100 : s.nr 100 = n)
    (h113 : s.nr 113 = width) (h135 : s.nr 135 = base) (h21 : s.nr 21 = start)
    (h60 : s.rr 60 = 0) (h61 : s.rr 61 = -1) :
    ∃ k ≤ 9 * rem + 1, let t := (arithmeticStep counterLeavesCode)^[k] s
      t.pc = 16 ∧ t.halted = false ∧ t.rr = s.rr ∧
      (∀ r, r ≠ 21 → r ≠ 22 → t.nr r = s.nr r) ∧
      (∀ v, start ≤ v → v < width →
        t.rm (base + (width + v)) = (if v < n then (0 : ℝ) else -1) ∧
        t.nm (base + (width + v)) = (if v < n then v else 0)) ∧
      ∀ addr, addr < base + (width + start) ∨ base + (width + width) ≤ addr →
        t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr := by
  induction rem generalizing s start with
  | zero =>
    have heq : width ≤ start := by omega
    refine ⟨1, by omega, ?_⟩
    simp [arithmeticStep, counterLeavesCode, hp, hh, h113, h21, heq]
    omega
  | succ rem ih =>
    have hlt : start < width := by omega
    by_cases hvn : start < n
    · let nm1 := Function.update s.nm (base + (width + start)) start
      let rm1 := Function.update s.rm (base + (width + start)) 0
      let nr1 := Function.update (Function.update s.nr 22 (base + (width + start))) 21 (start + 1)
      let t := {s with pc := 5, nr := nr1, nm := nm1, rm := rm1}
      have hstep : (arithmeticStep counterLeavesCode)^[9] s = t := by
        simp [Function.iterate_succ_apply', arithmeticStep, counterLeavesCode, hp, hh,
          h113, h21, hlt.not_ge, h135, h100, hvn.not_ge, h60, h133, t, nr1, nm1, rm1, Nat.add_assoc]
      have reg (r : ℕ) (a : r ≠ 21) (b : r ≠ 22) : t.nr r = s.nr r := by simp [t, nr1, a, b]
      obtain ⟨k, hk, pc, hr, rr, regs, leaves, frame⟩ := ih t (start + 1) (by omega) rfl hh
        ((reg _ (by decide) (by decide)).trans h0) ((reg _ (by decide) (by decide)).trans h133)
        ((reg _ (by decide) (by decide)).trans h100) ((reg _ (by decide) (by decide)).trans h113)
        ((reg _ (by decide) (by decide)).trans h135) (by simp [t, nr1]) h60 h61
      refine ⟨k + 9, by omega, ?_⟩
      dsimp only
      rw [Function.iterate_add_apply, hstep]
      refine ⟨pc, hr, rr, fun r a b => (regs r a b).trans (reg r a b), ?_, ?_⟩
      · intro v hv1 hv2
        rcases eq_or_lt_of_le hv1 with rfl | hv'
        · have hf := frame (base + (width + start)) (Or.inl (by omega))
          rw [hf.1, hf.2]; simp [t, nm1, rm1, hvn]
        · exact leaves v hv' hv2
      · intro addr haddr
        have hf := frame addr (by rcases haddr with h | h <;> [exact Or.inl (by omega); exact Or.inr h])
        rw [hf.1, hf.2]
        have hne : addr ≠ base + (width + start) := by rcases haddr with h | h <;> omega
        simp [t, nm1, rm1, hne]
    · have hge : n ≤ start := by omega
      let nm1 := Function.update s.nm (base + (width + start)) 0
      let rm1 := Function.update s.rm (base + (width + start)) (-1)
      let nr1 := Function.update (Function.update s.nr 22 (base + (width + start))) 21 (start + 1)
      let t := {s with pc := 5, nr := nr1, nm := nm1, rm := rm1}
      have hstep : (arithmeticStep counterLeavesCode)^[8] s = t := by
        simp [Function.iterate_succ_apply', arithmeticStep, counterLeavesCode, hp, hh,
          h113, h21, hlt.not_ge, h135, h100, hge, h0, h61, h133, t, nr1, nm1, rm1, Nat.add_assoc]
      have reg (r : ℕ) (a : r ≠ 21) (b : r ≠ 22) : t.nr r = s.nr r := by simp [t, nr1, a, b]
      obtain ⟨k, hk, pc, hr, rr, regs, leaves, frame⟩ := ih t (start + 1) (by omega) rfl hh
        ((reg _ (by decide) (by decide)).trans h0) ((reg _ (by decide) (by decide)).trans h133)
        ((reg _ (by decide) (by decide)).trans h100) ((reg _ (by decide) (by decide)).trans h113)
        ((reg _ (by decide) (by decide)).trans h135) (by simp [t, nr1]) h60 h61
      refine ⟨k + 8, by omega, ?_⟩
      dsimp only
      rw [Function.iterate_add_apply, hstep]
      refine ⟨pc, hr, rr, fun r a b => (regs r a b).trans (reg r a b), ?_, ?_⟩
      · intro v hv1 hv2
        rcases eq_or_lt_of_le hv1 with rfl | hv'
        · have hf := frame (base + (width + start)) (Or.inl (by omega))
          rw [hf.1, hf.2]; simp [t, nm1, rm1, hvn]
        · exact leaves v hv' hv2
      · intro addr haddr
        have hf := frame addr (by rcases haddr with h | h <;> [exact Or.inl (by omega); exact Or.inr h])
        rw [hf.1, hf.2]
        have hne : addr ≠ base + (width + start) := by rcases haddr with h | h <;> omega
        simp [t, nm1, rm1, hne]

private theorem counterHeapInitCode_correct (s : ArithmeticState) (base width n : ℕ)
    (hwpos : 0 < width) (hp : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h133 : s.nr 133 = 1) (h100 : s.nr 100 = n)
    (h113 : s.nr 113 = width) (h135 : s.nr 135 = base) :
    ∃ k ≤ 9 * width + 14 * (width - 1) + 11,
      let t := (arithmeticStep counterHeapInitCode)^[k] s
      t.pc = 38 ∧ t.halted = false ∧
      MaxHeapInv n width base (fun _ => (0 : ℝ)) t.nm t.rm ∧
      (∀ r, r ≠ 21 → r ≠ 22 → (r < 80 ∨ 89 < r) → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      ∀ addr, addr < base ∨ base + 2 * width ≤ addr →
        t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr := by
  let a := {s with
    pc := 5
    nr := Function.update s.nr 21 0
    rr := Function.update (Function.update s.rr 60 0) 61 (-1)
    nm := Function.update s.nm base 0
    rm := Function.update s.rm base 0}
  have hpre : (arithmeticStep counterLeavesCode)^[5] s = a := by
    simp [Function.iterate_succ_apply', arithmeticStep, counterLeavesCode, hp, hh, h135, h0, a]
  obtain ⟨k1, hk1, pc1, hr1, rr1, nr1, leaves1, frame1⟩ :=
    counterLeaves_loop a base width n 0 width (by omega) rfl hh
      (by simp [a, h0]) (by simp [a, h133]) (by simp [a, h100])
      (by simp [a, h113]) (by simp [a, h135]) (by simp [a]) (by simp [a]) (by simp [a])
  let s1 := (arithmeticStep counterLeavesCode)^[k1] a
  have run1 : (arithmeticStep counterHeapInitCode)^[k1 + 5] s = s1 := by
    have lay : placedArithBlock ([] : List ArithmeticInstruction) counterLeavesCode
        ([.natAdd 86 135 0, .natSub 85 113 133] ++ heapBottomUpCode.map (relocateArithmetic 18)) =
        counterHeapInitCode := rfl
    have pl := placed_arith_iterate [] counterLeavesCode
      ([.natAdd 86 135 0, .natSub 85 113 133] ++ heapBottomUpCode.map (relocateArithmetic 18))
      (k1 + 5) s (by rw [Function.iterate_add_apply, hpre]; exact hr1)
    rw [lay] at pl
    have hmap : counterLeavesCode.map (relocateArithmetic 0) = counterLeavesCode := rfl
    simpa [arithmeticAt, hmap, s1, Function.iterate_add_apply, hpre] using pl
  let s2 := {s1 with
    pc := 18
    nr := Function.update (Function.update s1.nr 86 base) 85 (width - 1)}
  have run2 : (arithmeticStep counterHeapInitCode)^[2] s1 = s2 := by
    have h135_1 : s1.nr 135 = base := (nr1 135 (by decide) (by decide)).trans (by simp [a, h135])
    have h0_1 : s1.nr 0 = 0 := (nr1 0 (by decide) (by decide)).trans (by simp [a, h0])
    have h113_1 : s1.nr 113 = width := (nr1 113 (by decide) (by decide)).trans (by simp [a, h113])
    have h133_1 : s1.nr 133 = 1 := (nr1 133 (by decide) (by decide)).trans (by simp [a, h133])
    have f16 : counterHeapInitCode[16]? = some (.natAdd 86 135 0) := rfl
    have f17 : counterHeapInitCode[17]? = some (.natSub 85 113 133) := rfl
    have hpc1 : s1.pc = 16 := pc1
    have hhr1 : s1.halted = false := hr1
    simp [Function.iterate_succ_apply', arithmeticStep, hpc1, hhr1, f16, f17, h135_1, h0_1,
      h113_1, h133_1, s2]
  let b3 := {s2 with pc := 0}
  have h0node : b3.rm (base + 0) = 0 ∧ b3.nm (base + 0) = 0 := by
    have hf := frame1 (base + 0) (Or.inl (by omega))
    change s1.rm (base + 0) = 0 ∧ s1.nm (base + 0) = 0
    rw [hf.1, hf.2]; simp [a]
  have hbu := heapBottomUpCode_correct b3 base width (fun _ => (0 : ℝ)) hwpos rfl hr1
    (by simp [b3, s2]) (by simp [b3, s2])
    (fun v hv => by
      have hl := leaves1 v (Nat.zero_le _) hv
      simpa [b3, s2, hv] using hl)
    h0node
  let s3 := (arithmeticStep heapBottomUpCode)^[14 * (width - 1) + 3] b3
  have run3 : (arithmeticStep counterHeapInitCode)^[14 * (width - 1) + 3] s2 = arithmeticAt 18 s3 := by
    have lay : placedArithBlock (counterLeavesCode ++ [.natAdd 86 135 0, .natSub 85 113 133])
        heapBottomUpCode [] = counterHeapInitCode := by
      dsimp only [placedArithBlock]
      rw [show (counterLeavesCode ++ [ArithmeticInstruction.natAdd 86 135 0,
        ArithmeticInstruction.natSub 85 113 133]).length = 18 from rfl]
      simp [counterHeapInitCode, List.append_assoc]
    have hlen : (counterLeavesCode ++ [ArithmeticInstruction.natAdd 86 135 0,
      ArithmeticInstruction.natSub 85 113 133]).length = 18 := rfl
    have hstart : arithmeticAt 18 b3 = s2 := rfl
    have it := placed_arith_iterate (counterLeavesCode ++ [ArithmeticInstruction.natAdd 86 135 0,
      ArithmeticInstruction.natSub 85 113 133])
      heapBottomUpCode [] (14 * (width - 1) + 3) b3 hbu.2.1
    rw [lay, hlen, hstart] at it
    exact it
  refine ⟨14 * (width - 1) + 3 + (2 + (k1 + 5)), by omega, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply, Function.iterate_add_apply _ 2 (k1 + 5), run1, run2, run3]
  refine ⟨by change 18 + s3.pc = 38; rw [hbu.1], hbu.2.1, hbu.2.2.1, ?_, ?_, ?_⟩
  · intro r hr21 hr22 hr80
    have e3 := hbu.2.2.2.1 r hr80
    have e2 : b3.nr r = s1.nr r := by
      simp [b3, s2, Function.update_of_ne (by omega : r ≠ 85), Function.update_of_ne (by omega : r ≠ 86)]
    exact e3.trans (e2.trans ((nr1 r hr21 hr22).trans (by simp [a, hr21])))
  · intro r hr60 hr61 hr80 hr81
    have e3 := hbu.2.2.2.2.1 r hr80 hr81
    have e2 : b3.rr r = s1.rr r := rfl
    exact e3.trans (e2.trans ((congrFun rr1 r).trans (by simp [a, hr60, hr61])))
  · intro addr haddr
    have hf3 : s3.nm addr = b3.nm addr ∧ s3.rm addr = b3.rm addr :=
      hbu.2.2.2.2.2 addr (by rcases haddr with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have hf1 := frame1 addr (by rcases haddr with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have hne0 : addr ≠ base := by rcases haddr with h | h <;> omega
    exact ⟨hf3.1.trans (hf1.1.trans (by simp [a, hne0])),
      hf3.2.trans (hf1.2.trans (by simp [a, hne0]))⟩

set_option maxHeartbeats 1500000 in
private theorem degreeLeaves_loop (s : ArithmeticState) (base width n d degHBase table start rem : ℕ)
    (invWeight thresh : ℝ) (degH degG : Fin n → ℝ)
    (hc : start + rem = width) (hle : n ≤ width) (hp : s.pc = 6) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h13 : s.nr 13 = d) (h100 : s.nr 100 = n) (h103 : s.nr 103 = degHBase)
    (h113 : s.nr 113 = width) (h120 : s.nr 120 = table) (h133 : s.nr 133 = 1)
    (h136 : s.nr 136 = base) (h21 : s.nr 21 = start)
    (h20 : s.rr 20 = invWeight) (h65 : s.rr 65 = -1) (h141 : s.rr 141 = thresh)
    (hsepDeg : ∀ v : Fin n, degHBase + v.val < base)
    (hsepTab : ∀ v : Fin n, table + v.val < base ∧ s.nm (table + v.val) + 1 < base)
    (hcount : ∀ v : Fin n, s.nm (degHBase + v.val) < 2 ^ (d + 1) ∧
      (s.nm (degHBase + v.val) : ℝ) * invWeight = degH v)
    (hdegG : ∀ v : Fin n, s.rm (s.nm (table + v.val) + 1) = degG v) :
    ∃ k ≤ (25 + (d + 1) * (5 * d + 10)) * rem + 1,
      let t := (arithmeticStep degreeLeavesCode)^[k] s
      t.pc = 51 ∧ t.halted = false ∧
      (∀ r, (r < 15 ∨ 23 ≤ r) → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → t.rr r = s.rr r) ∧
      (∀ v, start ≤ v → v < width →
        t.rm (base + (width + v)) = (if hv : v < n then
          (if thresh < |degH ⟨v, hv⟩ - degG ⟨v, hv⟩| then (1 : ℝ) else 0) else -1) ∧
        t.nm (base + (width + v)) = (if v < n then v else 0)) ∧
      ∀ addr, addr < base + (width + start) ∨ base + (width + width) ≤ addr →
        t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr := by
  induction rem generalizing s start with
  | zero =>
    have heq : width ≤ start := by omega
    refine ⟨1, by omega, ?_⟩
    simp [arithmeticStep, degreeLeavesCode, hp, hh, h113, h21, heq]
    omega
  | succ rem ih =>
    have hlt : start < width := by omega
    by_cases hvn : start < n
    · have f6 : degreeLeavesCode[6]? = some (.natBranch 113 21 51 7) := rfl
      have f7 : degreeLeavesCode[7]? = some (.natBranch 100 21 45 8) := rfl
      have f8 : degreeLeavesCode[8]? = some (.natAdd 22 103 21) := rfl
      have f9 : degreeLeavesCode[9]? = some (.natLoad 15 22) := rfl
      let v : Fin n := ⟨start, hvn⟩
      let s1 := {s with
        pc := 10
        nr := Function.update (Function.update s.nr 22 (degHBase + start)) 15 (s.nm (degHBase + start))}
      have runA : (arithmeticStep degreeLeavesCode)^[4] s = s1 := by
        have hlt' : ¬ width ≤ start := by omega
        have hvn' : ¬ n ≤ start := by omega
        simp [Function.iterate_succ_apply', arithmeticStep, f6, f7, f8, f9, hp, hh,
          h113, h21, hlt', h100, hvn', h103, s1]
      let a1 := {s1 with pc := 0}
      obtain ⟨kntr, hkntr, pcntr, hhntr, r60ntr, nrntr, rrntr, nmntr, rmntr⟩ :=
        natToRealKernel_correct d (s.nm (degHBase + start)) a1 rfl hh
          (by simp [a1, s1, h0]) (by simp [a1, s1, h13]) (by simp [a1, s1]) (hcount v).1
      let s2 := (arithmeticStep natToRealKernel)^[kntr] a1
      have runB : (arithmeticStep degreeLeavesCode)^[kntr] s1 = arithmeticAt 10 s2 := by
        have lay : placedArithBlock (degreeLeavesCode.take 10) natToRealKernel (degreeLeavesCode.drop 27) =
            degreeLeavesCode := rfl
        have h10 : (degreeLeavesCode.take 10).length = 10 := rfl
        have hst : arithmeticAt 10 a1 = s1 := rfl
        have it := placed_arith_iterate (degreeLeavesCode.take 10) natToRealKernel
          (degreeLeavesCode.drop 27) kntr a1 hhntr
        rw [lay, h10, hst] at it
        exact it
      let s3 := arithmeticAt 10 s2
      have hs3_pc : s3.pc = 27 := by
        have hpc2 : s2.pc = 17 := pcntr
        simp [s3, arithmeticAt, hpc2]
      have hs3_hh : s3.halted = false := hhntr
      have hs3_nr (r : ℕ) (hr : r < 15 ∨ 20 ≤ r) (hr22 : r ≠ 22) : s3.nr r = s.nr r := by
        change s2.nr r = s.nr r
        exact (nrntr r hr).trans (by simp [a1, s1, show r ≠ 15 by omega, hr22])
      have hs3_rr (r : ℕ) (hr60 : r ≠ 60) (hr64 : r ≠ 64) : s3.rr r = s.rr r :=
        (rrntr r hr60 hr64).trans rfl
      have hs3_nm : s3.nm = s.nm := nmntr
      have hs3_rm : s3.rm = s.rm := rmntr
      let dH := degH v
      let dG := degG v
      have hdH : (s2.rr 60) * s3.rr 20 = dH := by
        change ((s2.rr 60) * s3.rr 20) = degH v
        rw [r60ntr, hs3_rr 20 (by decide) (by decide), h20]
        exact (hcount v).2
      have htabv : s3.nm (table + start) = s.nm (table + start) := by rw [hs3_nm]
      have hdgv : s3.rm (s.nm (table + start) + 1) = dG := by
        rw [hs3_rm]; exact hdegG v
      let score : ℝ := if thresh < |dH - dG| then 1 else 0
      -- Execute PC 27..32 (5 steps), then 32..36 (2 or 3), then 36..40 (2 or 3), then 40..6 (7)
      let nrMid := Function.update s3.nr 22 (s.nm (table + start) + 1)
      let rrMid := Function.update (Function.update s3.rr 61 dH) 62 dG
      have h27 : degreeLeavesCode[27]? = some (.realMul 61 60 20) := rfl
      have h28 : degreeLeavesCode[28]? = some (.natAdd 22 120 21) := rfl
      have h29 : degreeLeavesCode[29]? = some (.natLoad 22 22) := rfl
      have h30 : degreeLeavesCode[30]? = some (.natAdd 22 22 133) := rfl
      have h31 : degreeLeavesCode[31]? = some (.realLoad 62 22) := rfl
      let s4 := {s3 with pc := 32, nr := nrMid, rr := rrMid}
      have hs3_rr60 : s3.rr 60 = s2.rr 60 := rfl
      have hdH' : s2.rr 60 * s.rr 20 = dH := by
        rw [← hs3_rr 20 (by decide) (by decide)]
        exact hdH
      have hdgv' : s.rm (s.nm (table + start) + 1) = dG := hdegG v
      have runC1 : (arithmeticStep degreeLeavesCode)^[5] s3 = s4 := by
        simp [Function.iterate_succ_apply', arithmeticStep, h27, h28, h29, h30, h31,
          hs3_pc, hs3_hh, hs3_nr 120 (Or.inr (by decide)) (by decide), h120,
          hs3_nr 21 (Or.inr (by decide)) (by decide), h21,
          hs3_nr 133 (Or.inr (by decide)) (by decide), h133,
          hs3_rr 20 (by decide) (by decide), hs3_rr60, htabv, hs3_rm, hdH', hdgv', s4, nrMid, rrMid]
      have h32 : degreeLeavesCode[32]? = some (.realBranch 61 62 35 33) := rfl
      have h33 : degreeLeavesCode[33]? = some (.realSub 63 61 62) := rfl
      have h34 : degreeLeavesCode[34]? = some (.jump 36) := rfl
      have h35 : degreeLeavesCode[35]? = some (.realSub 63 62 61) := rfl
      let diff : ℝ := |dH - dG|
      have hbranchAbs : ∃ ka ≤ 3, (arithmeticStep degreeLeavesCode)^[ka] s4 =
          {s4 with pc := 36, rr := Function.update s4.rr 63 diff} := by
        by_cases hle' : dH ≤ dG
        · refine ⟨2, by decide, ?_⟩
          have habs : dG - dH = diff := by dsimp [diff]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle')]
          simp [Function.iterate_succ_apply', arithmeticStep, h32, h35, hs3_hh, s4, rrMid, hle', habs]
        · refine ⟨3, by decide, ?_⟩
          have habs : dH - dG = diff := by dsimp [diff]; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hle'))]
          simp [Function.iterate_succ_apply', arithmeticStep, h32, h33, h34, hs3_hh, s4, rrMid, hle', habs]
      obtain ⟨ka, hka, hrunC2⟩ := hbranchAbs
      let s5 := {s4 with pc := 36, rr := Function.update s4.rr 63 diff}
      have h36 : degreeLeavesCode[36]? = some (.realBranch 63 141 37 39) := rfl
      have h37 : degreeLeavesCode[37]? = some (.realConst 63 0) := rfl
      have h38 : degreeLeavesCode[38]? = some (.jump 40) := rfl
      have h39 : degreeLeavesCode[39]? = some (.realConst 63 1) := rfl
      have hbranchCmp : ∃ kb ≤ 3, (arithmeticStep degreeLeavesCode)^[kb] s5 =
          {s5 with pc := 40, rr := Function.update s5.rr 63 score} := by
        by_cases hth : diff ≤ thresh
        · refine ⟨3, by decide, ?_⟩
          have hsc : (0 : ℝ) = score := by simp [score, diff, not_lt.mpr hth]
          simp [Function.iterate_succ_apply', arithmeticStep, h36, h37, h38, hs3_hh, s5, s4, rrMid,
            hs3_rr 141 (by decide) (by decide), h141, hth, hsc]
        · refine ⟨2, by decide, ?_⟩
          have hsc : (1 : ℝ) = score := by simp [score, diff, not_le.mp hth]
          simp [Function.iterate_succ_apply', arithmeticStep, h36, h39, hs3_hh, s5, s4, rrMid,
            hs3_rr 141 (by decide) (by decide), h141, hth, hsc]
      obtain ⟨kb, hkb, hrunC3⟩ := hbranchCmp
      let s6 := {s5 with pc := 40, rr := Function.update s5.rr 63 score}
      have h40 : degreeLeavesCode[40]? = some (.natAdd 22 113 21) := rfl
      have h41 : degreeLeavesCode[41]? = some (.natAdd 22 136 22) := rfl
      have h42 : degreeLeavesCode[42]? = some (.natStore 22 21) := rfl
      have h43 : degreeLeavesCode[43]? = some (.realStore 22 63) := rfl
      have h44 : degreeLeavesCode[44]? = some (.jump 49) := rfl
      have h49 : degreeLeavesCode[49]? = some (.natAdd 21 21 133) := rfl
      have h50 : degreeLeavesCode[50]? = some (.jump 6) := rfl
      let nrFin := Function.update (Function.update s6.nr 22 (base + (width + start))) 21 (start + 1)
      let nmFin := Function.update s.nm (base + (width + start)) start
      let rmFin := Function.update s.rm (base + (width + start)) score
      let s7 := {s6 with pc := 6, nr := nrFin, nm := nmFin, rm := rmFin}
      have runC4 : (arithmeticStep degreeLeavesCode)^[7] s6 = s7 := by
        simp [Function.iterate_succ_apply', arithmeticStep, h40, h41, h42, h43, h44, h49, h50,
          hs3_hh, s6, s5, s4, nrMid, hs3_nr 113 (Or.inr (by decide)) (by decide), h113,
          hs3_nr 21 (Or.inr (by decide)) (by decide), h21,
          hs3_nr 136 (Or.inr (by decide)) (by decide), h136,
          hs3_nr 133 (Or.inr (by decide)) (by decide), h133, hs3_nm, hs3_rm,
          s7, nrFin, nmFin, rmFin, Nat.add_assoc]
      have hs7_nr (r : ℕ) (hr : r < 15 ∨ 23 ≤ r) : s7.nr r = s.nr r := by
        change nrFin r = s.nr r
        simp only [nrFin, Function.update_of_ne (by omega : r ≠ 21),
          Function.update_of_ne (by omega : r ≠ 22), s6, s5, s4, nrMid]
        exact hs3_nr r (by rcases hr with h | h; exact Or.inl h; exact Or.inr (by omega)) (by omega)
      have hs7_rr (r : ℕ) (hr60 : r ≠ 60) (hr61 : r ≠ 61) (hr62 : r ≠ 62) (hr63 : r ≠ 63) (hr64 : r ≠ 64) :
          s7.rr r = s.rr r := by
        change (Function.update s5.rr 63 score) r = s.rr r
        simp only [Function.update_of_ne hr63, s5, s4, rrMid, Function.update_of_ne hr62, Function.update_of_ne hr61]
        exact hs3_rr r hr60 hr64
      have hne_base (x : ℕ) (hx : x < base) : x ≠ base + (width + start) := by omega
      have hsepDeg' : ∀ u : Fin n, degHBase + u.val < base := hsepDeg
      have hsepTab' : ∀ u : Fin n, table + u.val < base ∧ s.nm (table + u.val) + 1 < base := hsepTab
      obtain ⟨krec, hkrec, pcR, hrR, nrR, rrR, leavesR, frameR⟩ := ih s7 (start + 1) (by omega) rfl hs3_hh
        ((hs7_nr 0 (Or.inl (by decide))).trans h0)
        ((hs7_nr 13 (Or.inl (by decide))).trans h13)
        ((hs7_nr 100 (Or.inr (by decide))).trans h100)
        ((hs7_nr 103 (Or.inr (by decide))).trans h103)
        ((hs7_nr 113 (Or.inr (by decide))).trans h113)
        ((hs7_nr 120 (Or.inr (by decide))).trans h120)
        ((hs7_nr 133 (Or.inr (by decide))).trans h133)
        ((hs7_nr 136 (Or.inr (by decide))).trans h136)
        (by simp [s7, nrFin])
        ((hs7_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
        ((hs7_rr 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h65)
        ((hs7_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h141)
        (fun u => ⟨(hsepTab' u).1, by
          have : s7.nm (table + u.val) = s.nm (table + u.val) :=
            Function.update_of_ne (hne_base _ (hsepTab' u).1) _ _
          rw [this]; exact (hsepTab' u).2⟩)
        (fun u => by
          have : s7.nm (degHBase + u.val) = s.nm (degHBase + u.val) :=
            Function.update_of_ne (hne_base _ (hsepDeg' u)) _ _
          rw [this]; exact hcount u)
        (fun u => by
          have hn : s7.nm (table + u.val) = s.nm (table + u.val) :=
            Function.update_of_ne (hne_base _ (hsepTab' u).1) _ _
          have hr' : s7.rm (s.nm (table + u.val) + 1) = s.rm (s.nm (table + u.val) + 1) :=
            Function.update_of_ne (hne_base _ (hsepTab' u).2) _ _
          rw [hn, hr']; exact hdegG u)
      have htot : (arithmeticStep degreeLeavesCode)^[krec + (7 + (kb + (ka + (5 + (kntr + 4)))))] s =
          (arithmeticStep degreeLeavesCode)^[krec] s7 := by
        iterate 6 rw [Function.iterate_add_apply]
        rw [runA, runB, runC1, hrunC2, hrunC3, runC4]
      have hmul : (25 + (d + 1) * (5 * d + 10)) * (rem + 1) =
          (25 + (d + 1) * (5 * d + 10)) * rem + (25 + (d + 1) * (5 * d + 10)) := Nat.mul_succ _ _
      refine ⟨krec + (7 + (kb + (ka + (5 + (kntr + 4))))), by omega, ?_⟩
      dsimp only; rw [htot]
      refine ⟨pcR, hrR, fun r hr => (nrR r hr).trans (hs7_nr r hr),
        fun r a b c d' e => (rrR r a b c d' e).trans (hs7_rr r a b c d' e), ?_, ?_⟩
      · intro w hw1 hw2
        rcases eq_or_lt_of_le hw1 with rfl | hw'
        · have hf := frameR (base + (width + start)) (Or.inl (by omega))
          rw [hf.1, hf.2]
          simp [s7, rmFin, nmFin, dif_pos hvn, if_pos hvn, score, dH, dG, v]
        · exact leavesR w hw' hw2
      · intro addr haddr
        have hf := frameR addr (by rcases haddr with h | h <;> [exact Or.inl (by omega); exact Or.inr h])
        rw [hf.1, hf.2]
        have hne : addr ≠ base + (width + start) := by rcases haddr with h | h <;> omega
        simp [s7, nmFin, rmFin, hne]
    · have hge : n ≤ start := by omega
      have f6 : degreeLeavesCode[6]? = some (.natBranch 113 21 51 7) := rfl
      have f7 : degreeLeavesCode[7]? = some (.natBranch 100 21 45 8) := rfl
      have f45 : degreeLeavesCode[45]? = some (.natAdd 22 113 21) := rfl
      have f46 : degreeLeavesCode[46]? = some (.natAdd 22 136 22) := rfl
      have f47 : degreeLeavesCode[47]? = some (.natStore 22 0) := rfl
      have f48 : degreeLeavesCode[48]? = some (.realStore 22 65) := rfl
      have f49 : degreeLeavesCode[49]? = some (.natAdd 21 21 133) := rfl
      have f50 : degreeLeavesCode[50]? = some (.jump 6) := rfl
      let nr1 := Function.update (Function.update s.nr 22 (base + (width + start))) 21 (start + 1)
      let nm1 := Function.update s.nm (base + (width + start)) 0
      let rm1 := Function.update s.rm (base + (width + start)) (-1)
      let s1 := {s with pc := 6, nr := nr1, nm := nm1, rm := rm1}
      have runDummy : (arithmeticStep degreeLeavesCode)^[8] s = s1 := by
        have hlt' : ¬ width ≤ start := by omega
        simp [Function.iterate_succ_apply', arithmeticStep, f6, f7, f45, f46, f47, f48, f49, f50,
          hp, hh, h113, h21, hlt', h100, hge, h136, h0, h65, h133, s1, nr1, nm1, rm1, Nat.add_assoc]
      have hs1_nr (r : ℕ) (a : r ≠ 21) (b : r ≠ 22) : s1.nr r = s.nr r := by simp [s1, nr1, a, b]
      have hne_base (x : ℕ) (hx : x < base) : x ≠ base + (width + start) := by omega
      obtain ⟨krec, hkrec, pcR, hrR, nrR, rrR, leavesR, frameR⟩ := ih s1 (start + 1) (by omega) rfl hh
        ((hs1_nr 0 (by decide) (by decide)).trans h0)
        ((hs1_nr 13 (by decide) (by decide)).trans h13)
        ((hs1_nr 100 (by decide) (by decide)).trans h100)
        ((hs1_nr 103 (by decide) (by decide)).trans h103)
        ((hs1_nr 113 (by decide) (by decide)).trans h113)
        ((hs1_nr 120 (by decide) (by decide)).trans h120)
        ((hs1_nr 133 (by decide) (by decide)).trans h133)
        ((hs1_nr 136 (by decide) (by decide)).trans h136)
        (by simp [s1, nr1]) h20 h65 h141
        (fun u => ⟨(hsepTab u).1, by
          have : s1.nm (table + u.val) = s.nm (table + u.val) :=
            Function.update_of_ne (hne_base _ (hsepTab u).1) _ _
          rw [this]; exact (hsepTab u).2⟩)
        (fun u => by
          have : s1.nm (degHBase + u.val) = s.nm (degHBase + u.val) :=
            Function.update_of_ne (hne_base _ (hsepDeg u)) _ _
          rw [this]; exact hcount u)
        (fun u => by
          have hn : s1.nm (table + u.val) = s.nm (table + u.val) :=
            Function.update_of_ne (hne_base _ (hsepTab u).1) _ _
          have hr' : s1.rm (s.nm (table + u.val) + 1) = s.rm (s.nm (table + u.val) + 1) :=
            Function.update_of_ne (hne_base _ (hsepTab u).2) _ _
          rw [hn, hr']; exact hdegG u)
      have hmul : (25 + (d + 1) * (5 * d + 10)) * (rem + 1) =
          (25 + (d + 1) * (5 * d + 10)) * rem + (25 + (d + 1) * (5 * d + 10)) := Nat.mul_succ _ _
      refine ⟨krec + 8, by omega, ?_⟩
      dsimp only
      rw [Function.iterate_add_apply, runDummy]
      refine ⟨pcR, hrR, fun r hr => (nrR r hr).trans (hs1_nr r (by omega) (by omega)), rrR, ?_, ?_⟩
      · intro w hw1 hw2
        rcases eq_or_lt_of_le hw1 with rfl | hw'
        · have hf := frameR (base + (width + start)) (Or.inl (by omega))
          rw [hf.1, hf.2]
          simp [s1, rm1, nm1, dif_neg hvn, hvn]
        · exact leavesR w hw' hw2
      · intro addr haddr
        have hf := frameR addr (by rcases haddr with h | h <;> [exact Or.inl (by omega); exact Or.inr h])
        rw [hf.1, hf.2]
        have hne : addr ≠ base + (width + start) := by rcases haddr with h | h <;> omega
        simp [s1, nm1, rm1, hne]

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem arithmeticAt_eq_of_pc' (off : ℕ) (x : ArithmeticState) (hx : x.pc = off) :
    arithmeticAt off { x with pc := 0 } = x := by
  rcases x with ⟨pc, nr, rr, nm, rm, halted⟩
  simp [arithmeticAt] at hx ⊢
  exact hx.symm

private theorem rp_lay1 :
    placedArithBlock rpPre saveIncidentCode
      (rpMid.map (relocateArithmetic 9) ++ realToNatKernel.map (relocateArithmetic 21)) =
      refreshPrepCode := by
  simp [placedArithBlock, refreshPrepCode, rpPre, List.append_assoc]

private theorem rp_lay2 :
    placedArithBlock (rpPre ++ saveIncidentCode.map (relocateArithmetic 3) ++
        rpMid.map (relocateArithmetic 9))
      realToNatKernel [] = refreshPrepCode := by
  have hlen : (rpPre ++ saveIncidentCode.map (relocateArithmetic 3) ++
      rpMid.map (relocateArithmetic 9)).length = 21 := by
    simp [rpPre, saveIncidentCode, rpMid]
  rw [placedArithBlock, hlen]
  simp [refreshPrepCode, List.append_assoc]

set_option maxHeartbeats 1500000 in
private theorem refreshPrepCode_correct {n : ℕ} (s : ArithmeticState)
    (d headHBase nextHBase table leaf posStart gapScratchBase worklistBase treeBase len : ℕ)
    (u : Fin n) (xs : List ℕ) (p : ℝ)
    (hp : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h10 : s.nr 10 = u.val) (h104 : s.nr 104 = headHBase)
    (h105 : s.nr 105 = nextHBase) (h114 : s.nr 114 = d) (h117 : s.nr 117 = leaf)
    (h120 : s.nr 120 = table) (h133 : s.nr 133 = 1) (h137 : s.nr 137 = worklistBase)
    (h138 : s.nr 138 = posStart) (h139 : s.nr 139 = gapScratchBase)
    (h131 : s.rr 131 = p)
    (hhead : s.nm (headHBase + u.val) = xs.headD 0)
    (hnd : xs.Nodup) (hpos : ∀ x ∈ xs, 0 < x)
    (hnext : ∀ x ∈ xs, s.nm (nextHBase + x) = listNext xs x)
    (hsep : ∀ x ∈ xs, nextHBase + x < worklistBase)
    (htab : s.nm (table + u.val) = treeBase) (htab_lt : table + u.val < worklistBase)
    (hlen : s.rm (treeBase + 1) = (len : ℝ)) (hlen_lt : len < 2 ^ (d + 1)) :
    ∃ k ≤ 6 * xs.length + (d + 1) * (5 * d + 10) + 25,
      let t := (arithmeticStep refreshPrepCode)^[k] s
      t.pc = 38 ∧ t.halted = false ∧
      t.nr 40 = len ∧ t.nr 41 = gapScratchBase ∧
      t.nr 55 = treeBase ∧ t.nr 56 = d ∧ t.nr 57 = leaf ∧ t.nr 58 = posStart ∧
      t.nr 147 = worklistBase + xs.length ∧
      t.rr 40 = p ∧
      (∀ i (hi : i < xs.length), t.nm (worklistBase + i) = xs[i]) ∧
      (∀ addr, addr < worklistBase ∨ worklistBase + xs.length ≤ addr → t.nm addr = s.nm addr) ∧
      t.rm = s.rm ∧
      (∀ r, (r < 13 ∨ (23 ≤ r ∧ r ≠ 40 ∧ r ≠ 41 ∧ (r < 55 ∨ 58 < r) ∧
        r ≠ 144 ∧ r ≠ 145 ∧ r ≠ 146 ∧ r ≠ 147)) → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 40 → r ≠ 60 → r ≠ 64 → t.rr r = s.rr r) := by
  let s1 := { s with
    pc := 3
    nr := Function.update (Function.update s.nr 144 (xs.headD 0)) 145 worklistBase }
  have run1 : (arithmeticStep refreshPrepCode)^[3] s = s1 := by
    have f0 : refreshPrepCode[0]? = some (.natAdd 144 104 10) := rfl
    have f1 : refreshPrepCode[1]? = some (.natLoad 144 144) := rfl
    have f2 : refreshPrepCode[2]? = some (.natAdd 145 137 0) := rfl
    simp [Function.iterate_succ_apply', arithmeticStep, f0, f1, f2, hp, hh,
      h104, h10, hhead, h137, h0, s1, Function.update_idem]
  let a1 := { s1 with pc := 0 }
  have ha1_nr (r : ℕ) (h144 : r ≠ 144) (h145 : r ≠ 145) : a1.nr r = s.nr r := by
    change s1.nr r = s.nr r
    simp [s1, h144, h145]
  have hsave := saveIncident_correct a1 xs nextHBase worklistBase rfl hh
    ((ha1_nr 0 (by decide) (by decide)).trans h0)
    ((ha1_nr 133 (by decide) (by decide)).trans h133)
    ((ha1_nr 105 (by decide) (by decide)).trans h105)
    (by simp [a1, s1])
    (by simp [a1, s1])
    hnd hpos hnext hsep
  let m2 := (arithmeticStep saveIncidentCode)^[6 * xs.length + 1] a1
  obtain ⟨pc2, hh2, nr145_2, nr2, rm2, rr2, buf2, frame2⟩ := hsave
  have run2 : (arithmeticStep refreshPrepCode)^[6 * xs.length + 1] s1 = arithmeticAt 3 m2 := by
    have hlen1 : rpPre.length = 3 := rfl
    have hst1 : arithmeticAt 3 a1 = s1 := arithmeticAt_eq_of_pc' 3 s1 rfl
    have pl := placed_arith_iterate rpPre saveIncidentCode
      (rpMid.map (relocateArithmetic 9) ++ realToNatKernel.map (relocateArithmetic 21))
      (6 * xs.length + 1) a1 hh2
    rw [rp_lay1, hlen1, hst1] at pl
    exact pl
  let s2 := arithmeticAt 3 m2
  have hs2_pc : s2.pc = 9 := by change 3 + m2.pc = 9; rw [pc2]
  have hs2_hh : s2.halted = false := hh2
  have hs2_nr (r : ℕ) (h144 : r ≠ 144) (h145 : r ≠ 145) (h146 : r ≠ 146) :
      s2.nr r = s.nr r := by
    change m2.nr r = s.nr r
    exact (nr2 r h144 h145 h146).trans (ha1_nr r h144 h145)
  have hs2_rr : s2.rr = s.rr := rr2
  have hs2_rm : s2.rm = s.rm := rm2
  have hs2_tab : s2.nm (table + u.val) = treeBase := by
    change m2.nm (table + u.val) = treeBase
    rw [frame2 (table + u.val) (Or.inl htab_lt)]
    exact htab
  have f9 : refreshPrepCode[9]? = some (.natAdd 147 145 0) := rfl
  have f10 : refreshPrepCode[10]? = some (.natAdd 55 120 10) := rfl
  have f11 : refreshPrepCode[11]? = some (.natLoad 55 55) := rfl
  have f12 : refreshPrepCode[12]? = some (.natAdd 56 114 0) := rfl
  have f13 : refreshPrepCode[13]? = some (.natAdd 57 117 0) := rfl
  have f14 : refreshPrepCode[14]? = some (.natAdd 58 138 0) := rfl
  have f15 : refreshPrepCode[15]? = some (.natAdd 41 139 0) := rfl
  have f16 : refreshPrepCode[16]? = some (.realConst 60 0) := rfl
  have f17 : refreshPrepCode[17]? = some (.realAdd 40 131 60) := rfl
  have f18 : refreshPrepCode[18]? = some (.natAdd 22 55 133) := rfl
  have f19 : refreshPrepCode[19]? = some (.realLoad 60 22) := rfl
  have f20 : refreshPrepCode[20]? = some (.natAdd 13 114 0) := rfl
  let nr3 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update s2.nr
      147 (worklistBase + xs.length)) 55 treeBase) 56 d) 57 leaf) 58 posStart)
      41 gapScratchBase) 22 (treeBase + 1)) 13 d
  let rr3 := Function.update (Function.update s2.rr 40 p) 60 (len : ℝ)
  let s3 := { s2 with pc := 21, nr := nr3, rr := rr3 }
  have run3 : (arithmeticStep refreshPrepCode)^[12] s2 = s3 := by
    have e0 : s2.nr 0 = 0 := (hs2_nr 0 (by decide) (by decide) (by decide)).trans h0
    have e145 : s2.nr 145 = worklistBase + xs.length := nr145_2
    have e120 : s2.nr 120 = table := (hs2_nr 120 (by decide) (by decide) (by decide)).trans h120
    have e10 : s2.nr 10 = u.val := (hs2_nr 10 (by decide) (by decide) (by decide)).trans h10
    have e114 : s2.nr 114 = d := (hs2_nr 114 (by decide) (by decide) (by decide)).trans h114
    have e117 : s2.nr 117 = leaf := (hs2_nr 117 (by decide) (by decide) (by decide)).trans h117
    have e138 : s2.nr 138 = posStart := (hs2_nr 138 (by decide) (by decide) (by decide)).trans h138
    have e139 : s2.nr 139 = gapScratchBase := (hs2_nr 139 (by decide) (by decide) (by decide)).trans h139
    have e133 : s2.nr 133 = 1 := (hs2_nr 133 (by decide) (by decide) (by decide)).trans h133
    have e131 : s2.rr 131 = p := by rw [hs2_rr]; exact h131
    have ermlen : s2.rm (treeBase + 1) = (len : ℝ) := by rw [hs2_rm]; exact hlen
    have hrr3 : Function.update (Function.update (Function.update s2.rr 60 0) 40 p) 60 (len : ℝ) = rr3 := by
      funext r
      by_cases h60 : r = 60 <;> by_cases h40 : r = 40 <;> simp [rr3, h60, h40]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    simp [arithmeticStep, f9, f10, f11, f12, f13, f14,
      f15, f16, f17, f18, f19, f20, hs2_pc, hs2_hh, e0, e145, e120, e10, hs2_tab,
      e114, e117, e138, e139, e133, e131, ermlen, s3, nr3, hrr3]
  let a3 := { s3 with pc := 0 }
  have ha3_0 : a3.nr 0 = 0 := by
    change nr3 0 = 0
    simp [nr3]; exact (hs2_nr 0 (by decide) (by decide) (by decide)).trans h0
  have ha3_13 : a3.nr 13 = d := by change nr3 13 = d; simp [nr3]
  have ha3_60 : a3.rr 60 = (len : ℝ) := by change rr3 60 = (len : ℝ); simp [rr3]
  have hrtn := realToNatKernel_correct d len a3 rfl hs2_hh ha3_0 ha3_13 ha3_60 hlen_lt
  obtain ⟨kr, hkr, pcr, hhr, h40r, nrr, rrr, nmr, rmr⟩ := hrtn
  let m4 := (arithmeticStep realToNatKernel)^[kr] a3
  have run4 : (arithmeticStep refreshPrepCode)^[kr] s3 = arithmeticAt 21 m4 := by
    have hlenL : (rpPre ++ saveIncidentCode.map (relocateArithmetic 3) ++
        rpMid.map (relocateArithmetic 9)).length = 21 := by
      simp [rpPre, saveIncidentCode, rpMid]
    have hst3 : arithmeticAt 21 a3 = s3 := arithmeticAt_eq_of_pc' 21 s3 rfl
    have pl := placed_arith_iterate
      (rpPre ++ saveIncidentCode.map (relocateArithmetic 3) ++ rpMid.map (relocateArithmetic 9))
      realToNatKernel [] kr a3 hhr
    rw [rp_lay2, hlenL, hst3] at pl
    exact pl
  refine ⟨kr + (12 + ((6 * xs.length + 1) + 3)), by omega, ?_⟩
  have hcomp : (arithmeticStep refreshPrepCode)^[kr + (12 + ((6 * xs.length + 1) + 3))] s =
      arithmeticAt 21 m4 := by
    iterate 3 rw [Function.iterate_add_apply]
    rw [run1, run2, run3, run4]
  rw [hcomp]
  have hm4_nr (r : ℕ) (h13 : r ≠ 13) (h22 : r ≠ 22) (h40 : r ≠ 40) (h41 : r ≠ 41)
      (h55 : r < 55 ∨ 58 < r) (h144 : r ≠ 144) (h145 : r ≠ 145) (h146 : r ≠ 146) (h147 : r ≠ 147) :
      r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → m4.nr r = s.nr r := by
    intro hr16
    rw [nrr r hr16]
    change nr3 r = s.nr r
    simp [nr3, h13, h22, h41, show r ≠ 55 by omega, show r ≠ 56 by omega,
      show r ≠ 57 by omega, show r ≠ 58 by omega, h147]
    exact hs2_nr r h144 h145 h146
  have hm4_rr (r : ℕ) (h40 : r ≠ 40) (h60 : r ≠ 60) (h64 : r ≠ 64) : m4.rr r = s.rr r := by
    rw [rrr r h60 h64]
    change rr3 r = s.rr r
    simp [rr3, h60, h40, hs2_rr]
  have hm4_nm : m4.nm = s2.nm := nmr
  have hm4_rm : m4.rm = s.rm := by rw [rmr]; exact hs2_rm
  refine ⟨by change 21 + m4.pc = 38; rw [pcr], hhr, h40r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm4_rm, ?_, ?_⟩
  · exact (nrr 41 (Or.inr ⟨by decide, by decide⟩)).trans (by change nr3 41 = _; simp [nr3])
  · exact (nrr 55 (Or.inr ⟨by decide, by decide⟩)).trans (by change nr3 55 = _; simp [nr3])
  · exact (nrr 56 (Or.inr ⟨by decide, by decide⟩)).trans (by change nr3 56 = _; simp [nr3])
  · exact (nrr 57 (Or.inr ⟨by decide, by decide⟩)).trans (by change nr3 57 = _; simp [nr3])
  · exact (nrr 58 (Or.inr ⟨by decide, by decide⟩)).trans (by change nr3 58 = _; simp [nr3])
  · exact (nrr 147 (Or.inr ⟨by decide, by decide⟩)).trans (by change nr3 147 = _; simp [nr3])
  · exact (rrr 40 (by decide) (by decide)).trans (by change rr3 40 = _; simp [rr3])
  · intro i hi
    change m4.nm (worklistBase + i) = xs[i]
    rw [hm4_nm]
    exact buf2 i hi
  · intro addr haddr
    change m4.nm addr = s.nm addr
    rw [hm4_nm]
    exact frame2 addr haddr
  · intro r hr
    rcases hr with hlt13 | ⟨hge23, h40, h41, h55, h144, h145, h146, h147⟩
    · exact hm4_nr r (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
        (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    · exact hm4_nr r (by omega) (by omega) h40 h41 h55 h144 h145 h146 h147 (Or.inr ⟨by omega, h40⟩)
  · exact hm4_rr

end AdaptiveRefresh.Main.RAMImplementation

end

set_option maxHeartbeats 3000000 in
theorem solution : (type_of% (@AdaptiveRefresh.Main.RAMImplementation.buildForestEntry_correct)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.counterHeapInitCode_correct)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.degreeLeaves_loop)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.gapCollector_with_frame_and_trace)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.heapBottomUpCode_correct)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.refreshPrepCode_correct)) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.buildForestEntry_correct,
    @AdaptiveRefresh.Main.RAMImplementation.counterHeapInitCode_correct,
    @AdaptiveRefresh.Main.RAMImplementation.degreeLeaves_loop,
    @AdaptiveRefresh.Main.RAMImplementation.gapCollector_with_frame_and_trace,
    @AdaptiveRefresh.Main.RAMImplementation.heapBottomUpCode_correct,
    @AdaptiveRefresh.Main.RAMImplementation.refreshPrepCode_correct⟩


