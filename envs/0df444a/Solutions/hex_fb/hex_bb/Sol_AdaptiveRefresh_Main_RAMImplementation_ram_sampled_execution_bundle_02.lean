-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.ram_sampled_execution_bundle_02
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T23:12:04.638334+00:00
-- url     : https://prove2.me/submissions/a4d2c357-4be5-40a6-9f19-f4215bebb6f6

import Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout

import Theorems.hex_6a.hex_32.Thm_AdaptiveRefresh_Main_RAMImplementation_counterPathKernel_restores_heap

import Theorems.hex_eb.hex_46.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_arith_iterate

import Theorems.hex_f2.hex_77.Thm_AdaptiveRefresh_Main_RAMImplementation_placed_online_iterate

import Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic

import Theorems.hex_a6.hex_c9.Thm_AdaptiveRefresh_Main_RAMImplementation_rankKernel_correct

import Theorems.hex_e3.hex_f7.Thm_AdaptiveRefresh_Main_RAMImplementation_rankKernel_nr_rr_frame

open AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

local notation "natToRealKernel_correct" => (And.right AdaptiveRefresh.Main.RAMImplementation.ram_rate_arithmetic)

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private structure CounterPathState (s : ArithmeticState) (links summary node : ℕ) : Prop where
  pc : s.pc = 2
  links_reg : s.nr 84 = links
  node_reg : s.nr 85 = node
  summary_reg : s.nr 86 = summary
  zero_reg : s.nr 87 = 0
  one_reg : s.nr 89 = 1
  running : s.halted = false

private def leftSummary (base node : ℕ) : ℕ := base + (node+node)

private def rightSummary (base node : ℕ) : ℕ := leftSummary base node + 1

private noncomputable def counterSummaryUpdate (base node : ℕ) (values : ℕ → ℝ)
    (ids : ℕ → ℕ) : (ℕ → ℝ) × (ℕ → ℕ) :=
  let l := leftSummary base node
  let r := rightSummary base node
  let winner := if values r ≤ values l then l else r
  (Function.update values (base+node) (max (values l) (values r)),
   Function.update ids (base+node) (ids winner))

private theorem counter_path_step (s : ArithmeticState) (links summary node : ℕ)
    (hs : CounterPathState s links summary node) (hn : 0 < node)
    (hsep : links+node ≠ summary+node) :
    let a := (arithmeticStep counterPathKernel)^[15] s
    CounterPathState a links summary (s.nm (links+node)) ∧
      (a.rm, a.nm) = counterSummaryUpdate summary node s.rm s.nm := by
  classical
  by_cases h : s.rm (summary+(node+node)+1) ≤ s.rm (summary+(node+node))
  · have hmax := max_eq_left h
    constructor
    · constructor <;>
        simp [Function.iterate_succ_apply', arithmeticStep, counterPathKernel, counterSummaryKernel,
          relocateArithmetic, hs.pc, hs.links_reg, hs.summary_reg, hs.zero_reg, hs.one_reg,
          hs.node_reg, hs.running, hn.not_ge, Function.update_of_ne hsep, h]
    · simp [Function.iterate_succ_apply', arithmeticStep, counterPathKernel, counterSummaryKernel,
        relocateArithmetic, hs.pc, hs.links_reg, hs.summary_reg, hs.zero_reg, hs.one_reg,
        hs.node_reg, hs.running, hn.not_ge, counterSummaryUpdate, leftSummary, rightSummary, h]
  · have hmax := max_eq_right (le_of_lt (lt_of_not_ge h))
    constructor
    · constructor <;>
        simp [Function.iterate_succ_apply', arithmeticStep, counterPathKernel, counterSummaryKernel,
          relocateArithmetic, hs.pc, hs.links_reg, hs.summary_reg, hs.zero_reg, hs.one_reg,
          hs.node_reg, hs.running, hn.not_ge, Function.update_of_ne hsep, h]
    · simp [Function.iterate_succ_apply', arithmeticStep, counterPathKernel, counterSummaryKernel,
        relocateArithmetic, hs.pc, hs.links_reg, hs.summary_reg, hs.zero_reg, hs.one_reg,
        hs.node_reg, hs.running, hn.not_ge, counterSummaryUpdate, leftSummary, rightSummary,
        h, hmax]

private theorem counter_chain_congr (parents parents' : ℕ → ℕ) (links node : ℕ)
    (path : List ℕ) (hchain : RankParentChain parents links node path)
    (hSame : ∀ x ∈ path, parents' (links+x) = parents (links+x)) :
    RankParentChain parents' links node path := by
  induction path generalizing node with
  | nil => exact hchain
  | cons x rest ih =>
    obtain ⟨hx,hp,htail⟩ := hchain
    refine ⟨hx,hp,?_⟩
    rw [hSame x List.mem_cons_self]
    exact ih _ htail (fun y hy => hSame y (List.mem_cons_of_mem _ hy))

private noncomputable def counterSummariesAlong (summary : ℕ) (path : List ℕ)
    (mem : (ℕ → ℝ) × (ℕ → ℕ)) : (ℕ → ℝ) × (ℕ → ℕ) :=
  path.foldl (fun acc node => counterSummaryUpdate summary node acc.1 acc.2) mem

private theorem counter_path_loop (s : ArithmeticState) (links summary node : ℕ)
    (path : List ℕ) (hs : CounterPathState s links summary node)
    (hchain : RankParentChain s.nm links node path)
    (hsep : ∀ x ∈ path, ∀ y ∈ path, links+x ≠ summary+y) :
    let a := (arithmeticStep counterPathKernel)^[15*path.length+1] s
    a.pc = 21 ∧ a.halted = false ∧
      (a.rm,a.nm) = counterSummariesAlong summary path (s.rm,s.nm) := by
  classical
  induction path generalizing s node with
  | nil =>
    change node = 0 at hchain
    simp [Function.iterate_one, arithmeticStep, counterPathKernel, counterSummariesAlong,
      hs.pc,hs.running,hs.node_reg,hs.zero_reg,hchain]
  | cons current rest ih =>
    obtain ⟨rfl,hpos,htail⟩ := hchain
    let a := (arithmeticStep counterPathKernel)^[15] s
    obtain ⟨ha,hmem⟩ := counter_path_step s links summary node hs hpos
      (hsep _ List.mem_cons_self _ List.mem_cons_self)
    change CounterPathState a links summary (s.nm (links+node)) at ha
    change (a.rm,a.nm) = counterSummaryUpdate summary node s.rm s.nm at hmem
    have hchain' : RankParentChain a.nm links (s.nm (links+node)) rest := by
      apply counter_chain_congr s.nm _ _ _ _ htail
      intro x hx
      have hne := hsep x (List.mem_cons_of_mem _ hx) node List.mem_cons_self
      have he := congrArg Prod.snd hmem
      change a.nm = _ at he
      rw [he]
      simp [counterSummaryUpdate,Function.update_apply,hne]
    have hrec := ih a (s.nm (links+node)) ha hchain'
      (fun x hx y hy => hsep x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    rw [show 15*(node :: rest).length+1 = (15*rest.length+1)+15 by simp; omega,
      Function.iterate_add_apply]
    change _ ∧ _ ∧ _ = counterSummariesAlong summary (node :: rest) (s.rm,s.nm)
    rw [show counterSummariesAlong summary (node :: rest) (s.rm,s.nm) =
      counterSummariesAlong summary rest (counterSummaryUpdate summary node s.rm s.nm) from rfl,
      ← hmem]
    exact hrec

private theorem counterPathKernel_correct (s : ArithmeticState) (links summary node : ℕ)
    (path : List ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (hl : s.nr 84 = links) (hs : s.nr 86 = summary) (hn : s.nr 85 = node)
    (hchain : RankParentChain s.nm links node path)
    (hsep : ∀ x ∈ path, ∀ y ∈ path, links+x ≠ summary+y) :
    let a := (arithmeticStep counterPathKernel)^[15*path.length+3] s
    a.pc = 21 ∧ a.halted = false ∧
      (a.rm,a.nm) = counterSummariesAlong summary path (s.rm,s.nm) := by
  let start := {s with pc := 2, nr := Function.update (Function.update s.nr 87 0) 89 1}
  have he : (arithmeticStep counterPathKernel)^[2] s = start := by
    simp [start,Function.iterate_succ_apply',arithmeticStep,counterPathKernel,hpc,hh]
  have hstart : CounterPathState start links summary node := by
    refine ⟨rfl,?_,?_,?_,?_,?_,hh⟩ <;> simp [start,hl,hs,hn]
  rw [show 15*path.length+3 = (15*path.length+1)+2 by omega, Function.iterate_add_apply,he]
  exact counter_path_loop start links summary node path hstart hchain hsep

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

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem heapUpdatePath_pos {p x : ℕ} (hx : x ∈ heapUpdatePath p) : 0 < x := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [heapUpdatePath] at hx
    split at hx
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | ht
      · exact Nat.pos_of_ne_zero ‹_›
      · exact ih (p / 2) (by omega) ht

private theorem heapUpdatePath_head {p : ℕ} (hp : 0 < p) : p ∈ heapUpdatePath p := by
  rw [heapUpdatePath, if_neg (by omega)]
  exact List.mem_cons_self

private theorem heapUpdatePath_div_mem {p c : ℕ} (hc : c ∈ heapUpdatePath p) (hdiv : 0 < c / 2) :
    c / 2 ∈ heapUpdatePath p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [heapUpdatePath] at hc ⊢
    split at hc
    · simp at hc
    · rename_i hp0
      rw [if_neg hp0]
      rcases List.mem_cons.mp hc with rfl | ht
      · exact List.mem_cons_of_mem _ (heapUpdatePath_head hdiv)
      · exact List.mem_cons_of_mem _ (ih (p / 2) (by omega) ht)

private theorem heapNode_eq_of_not_ancestor {n width : ℕ} (score : Fin n → ℝ) (u : Fin n) (newVal : ℝ)
    (hle : n ≤ width) (node : ℕ) (hnode : node < 2 * width)
    (hne : node ≠ width + u.val)
    (hnot : node ∉ heapUpdatePath ((width + u.val) / 2)) :
    heapNodeVal n width (Function.update score u newVal) node = heapNodeVal n width score node ∧
    heapNodeWin n width (Function.update score u newVal) node = heapNodeWin n width score node := by
  suffices h : ∀ d node, d = 2 * width - node → node < 2 * width →
      node ≠ width + u.val → node ∉ heapUpdatePath ((width + u.val) / 2) →
      heapNodeVal n width (Function.update score u newVal) node = heapNodeVal n width score node ∧
      heapNodeWin n width (Function.update score u newVal) node = heapNodeWin n width score node from
    h (2 * width - node) node rfl hnode hne hnot
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro node hd hnode hne hnot
    by_cases h0 : node = 0
    · subst h0
      simp [heapNode_zero]
    · by_cases hl : width ≤ node
      · have hv : node - width < width := by omega
        have hnw : node = width + (node - width) := by omega
        have hvn : node - width ≠ u.val := by omega
        have hl1 := heapNode_leaf (Function.update score u newVal) hv
        have hl2 := heapNode_leaf score hv
        rw [← hnw] at hl1 hl2
        rw [hl1.1, hl1.2, hl2.1, hl2.2]
        constructor
        · split_ifs with hvn'
          · exact Function.update_of_ne (fun heq => hvn (congrArg Fin.val heq)) _ _
          · rfl
        · rfl
      · have h1 : 1 ≤ node := by omega
        have h2 : node < width := by omega
        have hL_lt : 2 * node < 2 * width := by omega
        have hR_lt : 2 * node + 1 < 2 * width := by omega
        have hL_ne : 2 * node ≠ width + u.val := by
          intro heq
          apply hnot
          have hdiv : (width + u.val) / 2 = node := by omega
          rw [hdiv]
          exact heapUpdatePath_head h1
        have hR_ne : 2 * node + 1 ≠ width + u.val := by
          intro heq
          apply hnot
          have hdiv : (width + u.val) / 2 = node := by omega
          rw [hdiv]
          exact heapUpdatePath_head h1
        have hL_not : 2 * node ∉ heapUpdatePath ((width + u.val) / 2) := by
          intro hmem
          apply hnot
          simpa [show (2 * node) / 2 = node by omega] using
            heapUpdatePath_div_mem hmem (by omega)
        have hR_not : 2 * node + 1 ∉ heapUpdatePath ((width + u.val) / 2) := by
          intro hmem
          apply hnot
          simpa [show (2 * node + 1) / 2 = node by omega] using
            heapUpdatePath_div_mem hmem (by omega)
        have hL := ih (2 * width - 2 * node) (by omega) (2 * node) rfl hL_lt hL_ne hL_not
        have hR := ih (2 * width - (2 * node + 1)) (by omega) (2 * node + 1) rfl hR_lt hR_ne hR_not
        have hi1 := heapNode_internal (Function.update score u newVal) h1 h2
        have hi2 := heapNode_internal score h1 h2
        rw [hi1.1, hi1.2, hi2.1, hi2.2, hL.1, hL.2, hR.1, hR.2]
        exact ⟨rfl, rfl⟩

private theorem counterPathKernel_step_regs (s : ArithmeticState) :
    (∀ r, r < 80 ∨ 89 < r → (arithmeticStep counterPathKernel s).nr r = s.nr r) ∧
    (∀ r, r ≠ 80 → r ≠ 81 → (arithmeticStep counterPathKernel s).rr r = s.rr r) := by
  by_cases hh : s.halted
  · simp [arithmeticStep, hh]
  · rcases Nat.lt_or_ge s.pc 21 with hpc | hpc
    · constructor
      · intro r hr
        interval_cases h : s.pc <;>
          simp [arithmeticStep, counterPathKernel, counterSummaryKernel, relocateArithmetic, h, hh] <;>
          (try split_ifs) <;>
          simp [Function.update_apply] <;>
          (try split_ifs) <;>
          omega
      · intro r h80 h81
        interval_cases h : s.pc <;>
          simp [arithmeticStep, counterPathKernel, counterSummaryKernel, relocateArithmetic, h, hh] <;>
          (try split_ifs) <;>
          simp [Function.update_apply, h80, h81]
    · have hnone : counterPathKernel[s.pc]? = none := by
        apply List.getElem?_eq_none
        have hlen : counterPathKernel.length = 21 := by
          simp [counterPathKernel, counterSummaryKernel]
        omega
      simp [arithmeticStep, hh, hnone]

private theorem counterPathKernel_regs_frame (k : ℕ) (s : ArithmeticState) :
    (∀ r, r < 80 ∨ 89 < r → ((arithmeticStep counterPathKernel)^[k] s).nr r = s.nr r) ∧
    (∀ r, r ≠ 80 → r ≠ 81 → ((arithmeticStep counterPathKernel)^[k] s).rr r = s.rr r) := by
  induction k generalizing s with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep := counterPathKernel_step_regs s
    have hrec := ih (arithmeticStep counterPathKernel s)
    exact ⟨fun r hr => (hrec.1 r hr).trans (hstep.1 r hr),
      fun r h80 h81 => (hrec.2 r h80 h81).trans (hstep.2 r h80 h81)⟩

private theorem counterSummariesAlong_frame (base : ℕ) (path : List ℕ)
    (mem : (ℕ → ℝ) × (ℕ → ℕ)) (addr : ℕ)
    (hnot : ∀ x ∈ path, addr ≠ base + x) :
    (counterSummariesAlong base path mem).1 addr = mem.1 addr ∧
    (counterSummariesAlong base path mem).2 addr = mem.2 addr := by
  induction path generalizing mem with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih =>
    have hne : addr ≠ base + x := hnot x List.mem_cons_self
    change (counterSummariesAlong base rest (counterSummaryUpdate base x mem.1 mem.2)).1 addr = mem.1 addr ∧
      (counterSummariesAlong base rest (counterSummaryUpdate base x mem.1 mem.2)).2 addr = mem.2 addr
    have hrec := ih (counterSummaryUpdate base x mem.1 mem.2)
      (fun y hy => hnot y (List.mem_cons_of_mem _ hy))
    have hu1 : (counterSummaryUpdate base x mem.1 mem.2).1 addr = mem.1 addr := by
      simp [counterSummaryUpdate, Function.update_of_ne hne]
    have hu2 : (counterSummaryUpdate base x mem.1 mem.2).2 addr = mem.2 addr := by
      simp [counterSummaryUpdate, Function.update_of_ne hne]
    exact ⟨hrec.1.trans hu1, hrec.2.trans hu2⟩

private theorem heapLeafUpdateCode_length : heapLeafUpdateCode.length = 28 := by
  simp [heapLeafUpdateCode, counterPathKernel, counterSummaryKernel]

private theorem heapLeafUpdateCode_correct {n : ℕ} (s : ArithmeticState)
    (width links base : ℕ) (u : Fin n) (score : Fin n → ℝ) (newVal : ℝ)
    (hp : s.pc = 0) (hh : s.halted = false)
    (hw : 0 < width) (hle : n ≤ width)
    (h0 : s.nr 0 = 0) (h21 : s.nr 21 = u.val) (h86 : s.nr 86 = base)
    (h113 : s.nr 113 = width) (h118 : s.nr 118 = links) (h63 : s.rr 63 = newVal)
    (hlinks : ∀ x < width * 2, s.nm (links + x) = x / 2)
    (hsep : links + width * 2 ≤ base)
    (hheap : MaxHeapInv n width base score s.nm s.rm) :
    ∃ k ≤ 15 * (width.log2 + 1) + 10,
      let t := (arithmeticStep heapLeafUpdateCode)^[k] s
      t.pc = 28 ∧ t.halted = false ∧
      MaxHeapInv n width base (Function.update score u newVal) t.nm t.rm ∧
      (∀ r, r ≠ 22 → r < 80 ∨ 89 < r → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base ∨ base + 2 * width ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  let leaf := width + u.val
  let parent := leaf / 2
  have hleaf_lt : leaf < width * 2 := by dsimp [leaf]; omega
  have hpar_eq : s.nm (links + leaf) = parent := hlinks leaf hleaf_lt
  have hne_links : links + leaf ≠ base + leaf := by omega
  let s1 : ArithmeticState :=
    { s with
      pc := 7
      nr := Function.update (Function.update (Function.update s.nr
        22 (base + leaf)) 85 parent) 84 links
      nm := Function.update s.nm (base + leaf) u.val
      rm := Function.update s.rm (base + leaf) newVal }
  have run1 : (arithmeticStep heapLeafUpdateCode)^[7] s = s1 := by
    have hp0 : heapLeafUpdateCode[0]? = some (.natAdd 22 113 21) := rfl
    have hp1 : heapLeafUpdateCode[1]? = some (.natAdd 85 118 22) := rfl
    have hp2 : heapLeafUpdateCode[2]? = some (.natLoad 85 85) := rfl
    have hp3 : heapLeafUpdateCode[3]? = some (.natAdd 84 118 0) := rfl
    have hp4 : heapLeafUpdateCode[4]? = some (.natAdd 22 86 22) := rfl
    have hp5 : heapLeafUpdateCode[5]? = some (.natStore 22 21) := rfl
    have hp6 : heapLeafUpdateCode[6]? = some (.realStore 22 63) := rfl
    simp [Function.iterate_succ_apply', arithmeticStep, hp0, hp1, hp2, hp3, hp4, hp5, hp6,
      hp, hh, h113, h21, h118, h0, h86, h63, leaf, parent, hpar_eq,
      Function.update_of_ne (show links + leaf ≠ base + leaf by omega), s1]
    ext r <;> simp [Function.update_apply] <;> split_ifs <;> omega
  let a1 := { s1 with pc := 0 }
  let score' := Function.update score u newVal
  let value := heapNodeVal n width score'
  let winner := heapNodeWin n width score'
  have h1_84 : a1.nr 84 = links := by simp [a1, s1]
  have h1_86 : a1.nr 86 = base := by simp [a1, s1, h86]
  have h1_85 : a1.nr 85 = parent := by simp [a1, s1]
  have h1_links : ∀ j ∈ heapUpdatePath parent, a1.nm (links + j) = j / 2 := by
    intro j hj
    have hjle : j ≤ parent := heapUpdatePath_le hj
    have hjlt : j < width * 2 := by omega
    have hne : links + j ≠ base + leaf := by omega
    change Function.update s.nm (base + leaf) u.val (links + j) = j / 2
    rw [Function.update_of_ne hne]
    exact hlinks j hjlt
  have h1_sep : ∀ x ∈ heapUpdatePath parent, ∀ y ∈ heapUpdatePath parent, links + x ≠ base + y := by
    intro x hx y _
    have hxle : x ≤ parent := heapUpdatePath_le hx
    omega
  have h1_clean : ∀ j < 2 * width, j ∉ heapUpdatePath parent →
      a1.rm (base + j) = value j ∧ a1.nm (base + j) = winner j := by
    intro j hj hnot
    change Function.update s.rm (base + leaf) newVal (base + j) = value j ∧
      Function.update s.nm (base + leaf) u.val (base + j) = winner j
    by_cases hjl : j = leaf
    · subst j
      rw [Function.update_self, Function.update_self]
      have huw : u.val < width := lt_of_lt_of_le u.isLt hle
      have hl' := heapNode_leaf score' huw
      have hva : value leaf = newVal := by
        dsimp [value, leaf]; rw [hl'.1, dif_pos u.isLt]; dsimp [score']; simp
      have hwi : winner leaf = u.val := by
        dsimp [winner, leaf]; rw [hl'.2, if_pos u.isLt]
      exact ⟨hva.symm, hwi.symm⟩
    · have hne : base + j ≠ base + leaf := by omega
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      have heq := heapNode_eq_of_not_ancestor score u newVal hle j hj (by dsimp [leaf]; omega) hnot
      have hcur := hheap j hj
      exact ⟨hcur.1.trans heq.1.symm, hcur.2.trans heq.2.symm⟩
  have h1_combine : ∀ j ∈ heapUpdatePath parent, 2 * j + 1 < 2 * width ∧
      value j = max (value (2 * j)) (value (2 * j + 1)) ∧
      winner j = (if value (2 * j + 1) ≤ value (2 * j) then winner (2 * j) else winner (2 * j + 1)) := by
    intro j hj
    have hjpos : 0 < j := heapUpdatePath_pos hj
    have hjle : j ≤ parent := heapUpdatePath_le hj
    have hjw : j < width := by dsimp [parent, leaf] at hjle; omega
    have hi := heapNode_internal score' hjpos hjw
    exact ⟨by omega, hi.1, hi.2⟩
  have hres := counterPathKernel_restores_heap a1 links base parent (2 * width) value winner
    rfl hh h1_84 h1_86 h1_85 h1_links h1_sep h1_clean h1_combine
  let cost := 15 * (heapUpdatePath parent).length + 3
  let s2 := (arithmeticStep counterPathKernel)^[cost] a1
  have hcost_le : cost ≤ 15 * (width.log2 + 1) + 3 := by
    have hlog : parent.log2 ≤ width.log2 := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (by dsimp [parent, leaf]; omega)
    have hc := hres.1
    dsimp [cost] at hc ⊢
    omega
  have run2 : (arithmeticStep heapLeafUpdateCode)^[cost] s1 = arithmeticAt 7 s2 := by
    have lay : placedArithBlock (heapLeafUpdateCode.take 7) counterPathKernel [] = heapLeafUpdateCode := rfl
    have hlen : (heapLeafUpdateCode.take 7).length = 7 := rfl
    have hst : arithmeticAt 7 a1 = s1 := rfl
    have it := placed_arith_iterate (heapLeafUpdateCode.take 7) counterPathKernel [] cost a1 hres.2.2.1
    rw [lay, hlen, hst] at it
    exact it
  have hrframe := counterPathKernel_regs_frame cost a1
  obtain ⟨_, _, hm_eq⟩ := counterPathKernel_correct a1 links base parent (heapUpdatePath parent)
    rfl hh h1_84 h1_86 h1_85 (heapUpdatePath_chain _ _ _ h1_links) h1_sep
  refine ⟨cost + 7, by omega, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply, run1, run2]
  refine ⟨by change 7 + s2.pc = 28; rw [hres.2.1], hres.2.2.1, hres.2.2.2, ?_, ?_, ?_⟩
  · intro r h22 hr80
    have h80_2 : s2.nr r = a1.nr r := hrframe.1 r hr80
    change s2.nr r = s.nr r
    rw [h80_2]
    have hne85 : r ≠ 85 := by omega
    have hne84 : r ≠ 84 := by omega
    simp [a1, s1, h22, hne85, hne84]
  · intro r h80 h81
    exact (hrframe.2 r h80 h81).trans rfl
  · intro addr haddr
    have ha2 : ∀ x ∈ heapUpdatePath parent, addr ≠ base + x := by
      intro x hx heq
      have hxpos := heapUpdatePath_pos hx
      have hxle := heapUpdatePath_le hx
      rcases haddr with h | h <;> omega
    have hfr := counterSummariesAlong_frame base (heapUpdatePath parent) (a1.rm, a1.nm) addr ha2
    change (s2.rm, s2.nm) = _ at hm_eq
    have hnm2 : s2.nm addr = a1.nm addr := (congrFun (congrArg Prod.snd hm_eq) addr).trans hfr.2
    have hrm2 : s2.rm addr = a1.rm addr := (congrFun (congrArg Prod.fst hm_eq) addr).trans hfr.1
    have hne_leaf : addr ≠ base + leaf := by rcases haddr with h | h <;> omega
    change s2.nm addr = s.nm addr ∧ s2.rm addr = s.rm addr
    rw [hnm2, hrm2]
    simp [a1, s1, hne_leaf]

private theorem degreeVertexUpdateCode_length : degreeVertexUpdateCode.length = 62 := by
  simp [degreeVertexUpdateCode, natToRealKernel, heapLeafUpdateCode_length]

private theorem degreeVertexUpdateCode_correct {n : ℕ} (s : ArithmeticState)
    (d degHBase links table base : ℕ) (invWeight thresh degH_u degG_u : ℝ)
    (u : Fin n) (score : Fin n → ℝ)
    (hp : s.pc = 0) (hh : s.halted = false)
    (hle : n ≤ 2 ^ d)
    (h0 : s.nr 0 = 0) (h21 : s.nr 21 = u.val) (h103 : s.nr 103 = degHBase)
    (h113 : s.nr 113 = 2 ^ d) (h114 : s.nr 114 = d) (h118 : s.nr 118 = links)
    (h120 : s.nr 120 = table) (h133 : s.nr 133 = 1) (h136 : s.nr 136 = base)
    (h20 : s.rr 20 = invWeight) (h141 : s.rr 141 = thresh)
    (hcount : s.nm (degHBase + u.val) < 2 ^ (d + 1) ∧ (s.nm (degHBase + u.val) : ℝ) * invWeight = degH_u)
    (hdegG : s.rm (s.nm (table + u.val) + 1) = degG_u)
    (hlinks : ∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2)
    (hsep : links + 2 ^ d * 2 ≤ base)
    (hheap : MaxHeapInv n (2 ^ d) base score s.nm s.rm) :
    let newScore := if thresh < |degH_u - degG_u| then (1 : ℝ) else 0
    ∃ k ≤ (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32,
      let t := (arithmeticStep degreeVertexUpdateCode)^[k] s
      t.pc = 62 ∧ t.halted = false ∧
      MaxHeapInv n (2 ^ d) base (Function.update score u newScore) t.nm t.rm ∧
      (∀ r, (r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 14 → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base ∨ base + 2 * 2 ^ d ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  dsimp only
  let s1 := { s with
    pc := 3
    nr := Function.update (Function.update (Function.update s.nr 13 d) 22 (degHBase + u.val))
      15 (s.nm (degHBase + u.val)) }
  have run1 : (arithmeticStep degreeVertexUpdateCode)^[3] s = s1 := by
    have f0 : degreeVertexUpdateCode[0]? = some (.natAdd 13 114 0) := rfl
    have f1 : degreeVertexUpdateCode[1]? = some (.natAdd 22 103 21) := rfl
    have f2 : degreeVertexUpdateCode[2]? = some (.natLoad 15 22) := rfl
    simp [Function.iterate_succ_apply', arithmeticStep, f0, f1, f2, hp, hh, h114, h0, h103, h21, s1]
  let a1 := { s1 with pc := 0 }
  obtain ⟨kntr, hkntr, pcntr, hhntr, r60ntr, nrntr, rrntr, nmntr, rmntr⟩ :=
    natToRealKernel_correct d (s.nm (degHBase + u.val)) a1 rfl hh
      (by simp [a1, s1, h0]) (by simp [a1, s1]) (by simp [a1, s1]) hcount.1
  let s2 := (arithmeticStep natToRealKernel)^[kntr] a1
  have run2 : (arithmeticStep degreeVertexUpdateCode)^[kntr] s1 = arithmeticAt 3 s2 := by
    have lay : placedArithBlock (degreeVertexUpdateCode.take 3) natToRealKernel
        (degreeVertexUpdateCode.drop 20) = degreeVertexUpdateCode := rfl
    have hlen : (degreeVertexUpdateCode.take 3).length = 3 := rfl
    have hst : arithmeticAt 3 a1 = s1 := rfl
    have it := placed_arith_iterate (degreeVertexUpdateCode.take 3) natToRealKernel
      (degreeVertexUpdateCode.drop 20) kntr a1 hhntr
    rw [lay, hlen, hst] at it
    exact it
  let s3 := arithmeticAt 3 s2
  have hs3_pc : s3.pc = 20 := by
    have hpc2 : s2.pc = 17 := pcntr
    simp [s3, arithmeticAt, hpc2]
  have hs3_hh : s3.halted = false := hhntr
  have hs3_nr (r : ℕ) (hr : r < 15 ∨ 20 ≤ r) (hr13 : r ≠ 13) (hr22 : r ≠ 22) : s3.nr r = s.nr r := by
    change s2.nr r = s.nr r
    exact (nrntr r hr).trans (by simp [a1, s1, hr13, show r ≠ 15 by omega, hr22])
  have hs3_rr (r : ℕ) (hr60 : r ≠ 60) (hr64 : r ≠ 64) : s3.rr r = s.rr r :=
    (rrntr r hr60 hr64).trans rfl
  have hs3_nm : s3.nm = s.nm := nmntr
  have hs3_rm : s3.rm = s.rm := rmntr
  have hdH' : s2.rr 60 * s.rr 20 = degH_u := by
    rw [r60ntr, h20]
    exact hcount.2
  have h20d : degreeVertexUpdateCode[20]? = some (.realMul 61 60 20) := rfl
  have h21d : degreeVertexUpdateCode[21]? = some (.natAdd 22 120 21) := rfl
  have h22d : degreeVertexUpdateCode[22]? = some (.natLoad 22 22) := rfl
  have h23d : degreeVertexUpdateCode[23]? = some (.natAdd 22 22 133) := rfl
  have h24d : degreeVertexUpdateCode[24]? = some (.realLoad 62 22) := rfl
  let nrMid := Function.update s3.nr 22 (s.nm (table + u.val) + 1)
  let rrMid := Function.update (Function.update s3.rr 61 degH_u) 62 degG_u
  let s4 := { s3 with pc := 25, nr := nrMid, rr := rrMid }
  have hs3_rr60 : s3.rr 60 = s2.rr 60 := rfl
  have run3 : (arithmeticStep degreeVertexUpdateCode)^[5] s3 = s4 := by
    simp [Function.iterate_succ_apply', arithmeticStep, h20d, h21d, h22d, h23d, h24d,
      hs3_pc, hs3_hh, hs3_nr 120 (Or.inr (by decide)) (by decide) (by decide), h120,
      hs3_nr 21 (Or.inr (by decide)) (by decide) (by decide), h21,
      hs3_nr 133 (Or.inr (by decide)) (by decide) (by decide), h133,
      hs3_rr 20 (by decide) (by decide), hs3_rr60, hs3_nm, hs3_rm, hdH', hdegG, s4, nrMid, rrMid]
  have h25d : degreeVertexUpdateCode[25]? = some (.realBranch 61 62 28 26) := rfl
  have h26d : degreeVertexUpdateCode[26]? = some (.realSub 63 61 62) := rfl
  have h27d : degreeVertexUpdateCode[27]? = some (.jump 29) := rfl
  have h28d : degreeVertexUpdateCode[28]? = some (.realSub 63 62 61) := rfl
  let diff := |degH_u - degG_u|
  have hbranchAbs : ∃ ka ≤ 3, (arithmeticStep degreeVertexUpdateCode)^[ka] s4 =
      { s4 with pc := 29, rr := Function.update s4.rr 63 diff } := by
    by_cases hle' : degH_u ≤ degG_u
    · refine ⟨2, by decide, ?_⟩
      have habs : degG_u - degH_u = diff := by dsimp [diff]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle')]
      simp [Function.iterate_succ_apply', arithmeticStep, h25d, h28d, hs3_hh, s4, rrMid, hle', habs]
    · refine ⟨3, by decide, ?_⟩
      have habs : degH_u - degG_u = diff := by dsimp [diff]; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hle'))]
      simp [Function.iterate_succ_apply', arithmeticStep, h25d, h26d, h27d, hs3_hh, s4, rrMid, hle', habs]
  obtain ⟨ka, hka, hrun4⟩ := hbranchAbs
  let s5 := { s4 with pc := 29, rr := Function.update s4.rr 63 diff }
  have h29d : degreeVertexUpdateCode[29]? = some (.realBranch 63 141 30 32) := rfl
  have h30d : degreeVertexUpdateCode[30]? = some (.realConst 63 0) := rfl
  have h31d : degreeVertexUpdateCode[31]? = some (.jump 33) := rfl
  have h32d : degreeVertexUpdateCode[32]? = some (.realConst 63 1) := rfl
  let newScore : ℝ := if thresh < |degH_u - degG_u| then 1 else 0
  have hbranchThr : ∃ kb ≤ 3, (arithmeticStep degreeVertexUpdateCode)^[kb] s5 =
      { s5 with pc := 33, rr := Function.update s5.rr 63 newScore } := by
    have hs4_hh : s4.halted = false := hs3_hh
    have hs4_141 : s4.rr 141 = thresh := by
      simp [s4, rrMid, hs3_rr 141 (by decide) (by decide), h141]
    by_cases hlt' : thresh < |degH_u - degG_u|
    · refine ⟨2, by decide, ?_⟩
      have hle'' : ¬ diff ≤ thresh := not_le.mpr hlt'
      simp [Function.iterate_succ_apply', arithmeticStep, h29d, h32d, hs4_hh, s5, hs4_141, hle'',
        newScore, hlt', Function.update_idem]
    · refine ⟨3, by decide, ?_⟩
      have hle'' : diff ≤ thresh := not_lt.mp hlt'
      simp [Function.iterate_succ_apply', arithmeticStep, h29d, h30d, h31d, hs4_hh, s5, hs4_141, hle'',
        newScore, hlt', Function.update_idem]
  obtain ⟨kb, hkb, hrun5⟩ := hbranchThr
  let s6 := { s5 with pc := 33, rr := Function.update s5.rr 63 newScore }
  have h33d : degreeVertexUpdateCode[33]? = some (.natAdd 86 136 0) := rfl
  let s7 := { s6 with pc := 34, nr := Function.update s6.nr 86 base }
  have run6 : (arithmeticStep degreeVertexUpdateCode)^[1] s6 = s7 := by
    have hs4_hh : s4.halted = false := hs3_hh
    have hs4_136 : s4.nr 136 = base := by
      simpa [s4, nrMid] using (hs3_nr 136 (Or.inr (by decide)) (by decide) (by decide)).trans h136
    have hs4_0 : s4.nr 0 = 0 := by
      simpa [s4, nrMid] using (hs3_nr 0 (Or.inl (by decide)) (by decide) (by decide)).trans h0
    simp [arithmeticStep, h33d, hs4_hh, hs4_136, hs4_0, s6, s5, s7, Function.update_idem]
  let a7 := { s7 with pc := 0 }
  have hwpos : 0 < 2 ^ d := Nat.two_pow_pos d
  have ha7_nr (r : ℕ) (hr : r < 13 ∨ (20 ≤ r ∧ r ≠ 22 ∧ r ≠ 86)) : a7.nr r = s.nr r := by
    change s7.nr r = s.nr r
    have hr86 : r ≠ 86 := by rcases hr with h | h <;> omega
    have hr22 : r ≠ 22 := by rcases hr with h | h <;> omega
    have hr13 : r ≠ 13 := by rcases hr with h | h <;> omega
    have hr15 : r < 15 ∨ 20 ≤ r := by rcases hr with h | h <;> omega
    simp [s7, s6, s5, s4, nrMid, hr86, hr22, hs3_nr r hr15 hr13 hr22]
  have ha7_rr (r : ℕ) (h60 : r ≠ 60) (h61 : r ≠ 61) (h62 : r ≠ 62) (h63 : r ≠ 63) (h64 : r ≠ 64) :
      a7.rr r = s.rr r := by
    change s7.rr r = s.rr r
    simp [s7, s6, s5, s4, rrMid, h63, h62, h61, hs3_rr r h60 h64]
  have ha7_nm : a7.nm = s.nm := hs3_nm
  have ha7_rm : a7.rm = s.rm := hs3_rm
  obtain ⟨ku, hku, pcu, hhu, hheapu, nru, rru, hframeu⟩ :=
    heapLeafUpdateCode_correct a7 (2 ^ d) links base u score newScore rfl hs3_hh
      hwpos hle
      ((ha7_nr 0 (Or.inl (by decide))).trans h0)
      ((ha7_nr 21 (Or.inr ⟨by omega, by decide, by decide⟩)).trans h21)
      (by simp [a7, s7])
      ((ha7_nr 113 (Or.inr ⟨by decide, by decide, by decide⟩)).trans h113)
      ((ha7_nr 118 (Or.inr ⟨by decide, by decide, by decide⟩)).trans h118)
      (by simp [a7, s7, s6])
      (fun x hx => by rw [ha7_nm]; exact hlinks x hx)
      hsep
      (by rw [ha7_nm, ha7_rm]; exact hheap)
  let s8 := (arithmeticStep heapLeafUpdateCode)^[ku] a7
  have run7 : (arithmeticStep degreeVertexUpdateCode)^[ku] s7 = arithmeticAt 34 s8 := by
    have lay : placedArithBlock (degreeVertexUpdateCode.take 34) heapLeafUpdateCode [] =
        degreeVertexUpdateCode := by
      simp [placedArithBlock, degreeVertexUpdateCode, natToRealKernel, List.take_append_of_le_length]
    have hlen : (degreeVertexUpdateCode.take 34).length = 34 := by
      simp [degreeVertexUpdateCode, natToRealKernel]
    have hst : arithmeticAt 34 a7 = s7 := rfl
    have it := placed_arith_iterate (degreeVertexUpdateCode.take 34) heapLeafUpdateCode [] ku a7 hhu
    rw [lay, hlen, hst] at it
    exact it
  have hlog2 : (2 ^ d).log2 = d := by
    rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]
  have htot : (arithmeticStep degreeVertexUpdateCode)^[ku + (1 + (kb + (ka + (5 + (kntr + 3)))))] s =
      arithmeticAt 34 s8 := by
    iterate 6 rw [Function.iterate_add_apply]
    rw [run1, run2, run3, hrun4, hrun5, run6, run7]
  refine ⟨ku + (1 + (kb + (ka + (5 + (kntr + 3))))), ?_, ?_⟩
  · rw [hlog2] at hku
    omega
  · rw [htot]
    refine ⟨by change 34 + s8.pc = 62; rw [pcu], hhu, hheapu, ?_, ?_, ?_⟩
    · intro r hr _
      have hr22 : r ≠ 22 := by rcases hr with h | h <;> omega
      have hr80 : r < 80 ∨ 89 < r := by rcases hr with h | ⟨_, h2⟩ <;> [exact Or.inl (by omega); exact h2]
      have hr86 : r ≠ 86 := by rcases hr with h | ⟨_, h2⟩ <;> omega
      have hr' : r < 13 ∨ (20 ≤ r ∧ r ≠ 22 ∧ r ≠ 86) := by
        rcases hr with h | ⟨h1, _⟩ <;> [exact Or.inl h; exact Or.inr ⟨by omega, hr22, hr86⟩]
      exact (nru r hr22 hr80).trans (ha7_nr r hr')
    · intro r h60 h61 h62 h63 h64 h80 h81
      exact (rru r h80 h81).trans (ha7_rr r h60 h61 h62 h63 h64)
    · intro addr haddr
      have hf := hframeu addr haddr
      change s8.nm addr = a7.nm addr ∧ s8.rm addr = a7.rm addr at hf
      change s8.nm addr = s.nm addr ∧ s8.rm addr = s.rm addr
      rw [hf.1, hf.2, ha7_nm, ha7_rm]
      exact ⟨rfl, rfl⟩

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem validActiveTree_congr_below {rm rm' : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    (d node : ℕ) (hv : ValidActiveTree rm base alive d node)
    (hrm : ∀ x < 2 ^ d * (node + 1), rm' (base + x) = rm (base + x)) :
    ValidActiveTree rm' base alive d node := by
  induction d generalizing node with
  | zero =>
    change rm' (base + node) = _
    rw [hrm node (by simp)]; exact hv
  | succ d ih =>
    refine ⟨?_, ih (2 * node) hv.2.1 ?_, ih (2 * node + 1) hv.2.2 ?_⟩
    · have hn : node < 2 ^ (d + 1) * (node + 1) := by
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

private theorem phase1Arith_length : phase1Arith.length = 31 := by
  simp [phase1Arith, heapLeafUpdateCode_length]

private theorem phase2PrefixArith_length : phase2PrefixArith.length = 6 := rfl

private theorem rankKernel_length' : rankKernel.length = 17 := by
  simp [rankKernel]

private theorem phase1Arith_correct {n : ℕ} (s : ArithmeticState)
    (d links base : ℕ) (u : Fin n) (score : Fin n → ℝ)
    (hp : s.pc = 0) (hh : s.halted = false) (hle : n ≤ 2 ^ d)
    (h0 : s.nr 0 = 0) (h10 : s.nr 10 = u.val) (h113 : s.nr 113 = 2 ^ d)
    (h118 : s.nr 118 = links) (h135 : s.nr 135 = base)
    (hlinks : ∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2)
    (hsep : links + 2 ^ d * 2 ≤ base)
    (hheap : MaxHeapInv n (2 ^ d) base score s.nm s.rm) :
    ∃ k ≤ 15 * (d + 1) + 13,
      let t := (arithmeticStep phase1Arith)^[k] s
      t.pc = 31 ∧ t.halted = false ∧
      MaxHeapInv n (2 ^ d) base (Function.update score u 0) t.nm t.rm ∧
      (∀ r, r ≠ 21 → r ≠ 22 → (r < 80 ∨ 89 < r) → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 63 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base ∨ base + 2 * 2 ^ d ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  let s1 := { s with
    pc := 3
    nr := Function.update (Function.update s.nr 21 u.val) 86 base
    rr := Function.update s.rr 63 0 }
  have run1 : (arithmeticStep phase1Arith)^[3] s = s1 := by
    have f0 : phase1Arith[0]? = some (.natAdd 21 10 0) := rfl
    have f1 : phase1Arith[1]? = some (.natAdd 86 135 0) := rfl
    have f2 : phase1Arith[2]? = some (.realConst 63 0) := rfl
    simp [Function.iterate_succ_apply', arithmeticStep, f0, f1, f2, hp, hh, h10, h0, h135, s1]
  let a1 := { s1 with pc := 0 }
  have ha1_nr (r : ℕ) (h21 : r ≠ 21) (h86 : r ≠ 86) : a1.nr r = s.nr r := by
    change s1.nr r = s.nr r
    simp [s1, h21, h86]
  have hwpos : 0 < 2 ^ d := Nat.two_pow_pos d
  obtain ⟨ku, hku, pcu, hhu, hheapu, nru, rru, hframeu⟩ :=
    heapLeafUpdateCode_correct a1 (2 ^ d) links base u score 0 rfl hh hwpos hle
      ((ha1_nr 0 (by decide) (by decide)).trans h0)
      (by simp [a1, s1])
      (by simp [a1, s1])
      ((ha1_nr 113 (by decide) (by decide)).trans h113)
      ((ha1_nr 118 (by decide) (by decide)).trans h118)
      (by simp [a1, s1])
      hlinks hsep hheap
  let s2 := (arithmeticStep heapLeafUpdateCode)^[ku] a1
  have run2 : (arithmeticStep phase1Arith)^[ku] s1 = arithmeticAt 3 s2 := by
    have lay : placedArithBlock (phase1Arith.take 3) heapLeafUpdateCode [] = phase1Arith := rfl
    have hlen : (phase1Arith.take 3).length = 3 := rfl
    have hst : arithmeticAt 3 a1 = s1 := rfl
    have it := placed_arith_iterate (phase1Arith.take 3) heapLeafUpdateCode [] ku a1 hhu
    rw [lay, hlen, hst] at it
    exact it
  have hlog2 : (2 ^ d).log2 = d := by rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]
  rw [hlog2] at hku
  refine ⟨ku + 3, by omega, ?_⟩
  dsimp only
  rw [Function.iterate_add_apply, run1, run2]
  refine ⟨by change 3 + s2.pc = 31; rw [pcu], hhu, hheapu, ?_, ?_, ?_⟩
  · intro r h21 h22 hr80
    have h86 : r ≠ 86 := by omega
    exact (nru r h22 hr80).trans (ha1_nr r h21 h86)
  · intro r h63 h80 h81
    exact (rru r h80 h81).trans (by simp [a1, s1, h63])
  · intro addr haddr
    exact hframeu addr haddr

private theorem phase45Arith_correct {n : ℕ} (s : ArithmeticState) (G : Graph)
    (d edgeUBase edgeVBase leaf links base idx : ℕ) (u : Fin n) (degG_u : ℝ)
    (l : ℕ) (score : Fin n → ℝ)
    (hp : s.pc = 0) (hh : s.halted = false) (hle : n ≤ 2 ^ d)
    (h0 : s.nr 0 = 0) (h10 : s.nr 10 = u.val) (h62 : s.nr 62 = l)
    (h108 : s.nr 108 = edgeUBase) (h109 : s.nr 109 = edgeVBase)
    (h113 : s.nr 113 = 2 ^ d) (h117 : s.nr 117 = leaf) (h118 : s.nr 118 = links)
    (h135 : s.nr 135 = base) (h65 : s.rr 65 = degG_u)
    (hidx : s.nm (leaf + l) = idx) (hltG : idx < G.length)
    (hU : s.nm (edgeUBase + idx) = G[idx].u) (hV : s.nm (edgeVBase + idx) = G[idx].v)
    (hinc : G[idx].u = u.val ∨ G[idx].v = u.val)
    (hu_lt : G[idx].u < n) (hv_lt : G[idx].v < n)
    (hlinks : ∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2)
    (hsep : links + 2 ^ d * 2 ≤ base)
    (hheap : MaxHeapInv n (2 ^ d) base score s.nm s.rm) :
    let e := G[idx]
    let other : Fin n := if h : e.u = u.val then ⟨e.v, hv_lt⟩ else ⟨e.u, hu_lt⟩
    ∃ k ≤ 15 * (d + 1) + 24,
      let t := (arithmeticStep phase45Arith)^[k] s
      t.pc = 42 ∧ t.halted = false ∧
      MaxHeapInv n (2 ^ d) base (Function.update score other (score other + degG_u)) t.nm t.rm ∧
      (∀ r, r ≠ 21 → r ≠ 22 → (r < 80 ∨ 89 < r) → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 63 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base ∨ base + 2 * 2 ^ d ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  dsimp only
  let e := G[idx]
  let other : Fin n := if h : e.u = u.val then ⟨e.v, hv_lt⟩ else ⟨e.u, hu_lt⟩
  have f0 : phase45Arith[0]? = some (.natAdd 22 117 62) := rfl
  have f1 : phase45Arith[1]? = some (.natLoad 22 22) := rfl
  have f2 : phase45Arith[2]? = some (.natAdd 21 108 22) := rfl
  have f3 : phase45Arith[3]? = some (.natLoad 21 21) := rfl
  let s1 := { s with
    pc := 4
    nr := Function.update (Function.update s.nr 22 idx) 21 e.u }
  have run1 : (arithmeticStep phase45Arith)^[4] s = s1 := by
    simp [Function.iterate_succ_apply', arithmeticStep, f0, f1, f2, f3, hp, hh,
      h117, h62, hidx, h108, hU, e, s1]
  have f4 : phase45Arith[4]? = some (.natBranch 21 10 5 9) := rfl
  have f5 : phase45Arith[5]? = some (.natBranch 10 21 6 9) := rfl
  have f6 : phase45Arith[6]? = some (.natAdd 21 109 22) := rfl
  have f7 : phase45Arith[7]? = some (.natLoad 21 21) := rfl
  have f8 : phase45Arith[8]? = some (.jump 9) := rfl
  have hs1_21 : s1.nr 21 = e.u := by simp [s1]
  have hs1_10 : s1.nr 10 = u.val := by simp [s1, h10]
  have hs1_22 : s1.nr 22 = idx := by simp [s1]
  have hs1_109 : s1.nr 109 = edgeVBase := by simp [s1, h109]
  have hbranch : ∃ kb ≤ 5, (arithmeticStep phase45Arith)^[kb] s1 =
      { s1 with pc := 9, nr := Function.update s1.nr 21 other.val } := by
    by_cases heq : e.u = u.val
    · refine ⟨5, by decide, ?_⟩
      have hoth : other.val = e.v := by simp [other, heq]
      simp [Function.iterate_succ_apply', arithmeticStep, f4, f5, f6, f7, f8, hh,
        h10, h109, heq, hV, hoth, e, s1, Function.update_idem]
    · have hoth : other.val = e.u := by simp [other, heq]
      by_cases hgt : e.u ≤ u.val
      · have hne : ¬ u.val ≤ e.u := by omega
        refine ⟨2, by decide, ?_⟩
        simp [Function.iterate_succ_apply', arithmeticStep, f4, f5, hh, h10,
          hgt, hne, hoth, s1, Function.update_idem]
      · refine ⟨1, by decide, ?_⟩
        simp [Function.iterate_succ_apply', arithmeticStep, f4, hh, h10,
          hgt, hoth, s1, Function.update_idem]
  obtain ⟨kb, hkb, hrun2⟩ := hbranch
  let s2 := { s1 with pc := 9, nr := Function.update s1.nr 21 other.val }
  have f9 : phase45Arith[9]? = some (.natAdd 22 113 21) := rfl
  have f10 : phase45Arith[10]? = some (.natAdd 22 135 22) := rfl
  have f11 : phase45Arith[11]? = some (.realLoad 63 22) := rfl
  have f12 : phase45Arith[12]? = some (.realAdd 63 63 65) := rfl
  have f13 : phase45Arith[13]? = some (.natAdd 86 135 0) := rfl
  have hs2_nr (r : ℕ) (h21 : r ≠ 21) (h22 : r ≠ 22) : s2.nr r = s.nr r := by
    simp [s2, s1, h21, h22]
  let oldVal := score other
  have hold : s.rm (base + (2 ^ d + other.val)) = oldVal := by
    have ho_lt : other.val < 2 ^ d := lt_of_lt_of_le other.isLt hle
    have hlt2 : 2 ^ d + other.val < 2 * 2 ^ d := by omega
    have hh_o := (hheap (2 ^ d + other.val) hlt2).1
    have hl_o := (heapNode_leaf score ho_lt).1
    rw [hh_o, hl_o, dif_pos other.isLt]
  let s3 := { s2 with
    pc := 14
    nr := Function.update (Function.update s2.nr 22 (base + (2 ^ d + other.val))) 86 base
    rr := Function.update s2.rr 63 (oldVal + degG_u) }
  have run3 : (arithmeticStep phase45Arith)^[5] s2 = s3 := by
    have hs1_hh : s1.halted = false := hh
    have hs1_113 : s1.nr 113 = 2 ^ d := by simp [s1, h113]
    have hs1_135 : s1.nr 135 = base := by simp [s1, h135]
    have hs1_0 : s1.nr 0 = 0 := by simp [s1, h0]
    have hs1_rr65 : s1.rr 65 = degG_u := h65
    have hs1_rm : s1.rm (base + (2 ^ d + other.val)) = oldVal := hold
    simp [Function.iterate_succ_apply', arithmeticStep, f9, f10, f11, f12, f13, hs1_hh,
      hs1_113, hs1_135, hs1_0, hs1_rr65, hs1_rm, s2, s3, Function.update_idem]
  let a3 := { s3 with pc := 0 }
  have ha3_nr (r : ℕ) (h21 : r ≠ 21) (h22 : r ≠ 22) (h86 : r ≠ 86) : a3.nr r = s.nr r := by
    change s3.nr r = s.nr r
    simp [s3, h22, h86, hs2_nr r h21 h22]
  have hwpos : 0 < 2 ^ d := Nat.two_pow_pos d
  obtain ⟨ku, hku, pcu, hhu, hheapu, nru, rru, hframeu⟩ :=
    heapLeafUpdateCode_correct a3 (2 ^ d) links base other score (oldVal + degG_u) rfl hh hwpos hle
      ((ha3_nr 0 (by decide) (by decide) (by decide)).trans h0)
      (by simp [a3, s3, s2])
      (by simp [a3, s3])
      ((ha3_nr 113 (by decide) (by decide) (by decide)).trans h113)
      ((ha3_nr 118 (by decide) (by decide) (by decide)).trans h118)
      (by simp [a3, s3])
      hlinks hsep hheap
  let s4 := (arithmeticStep heapLeafUpdateCode)^[ku] a3
  have run4 : (arithmeticStep phase45Arith)^[ku] s3 = arithmeticAt 14 s4 := by
    have lay : placedArithBlock (phase45Arith.take 14) heapLeafUpdateCode [] = phase45Arith := by
      simp [placedArithBlock, phase45Arith, phase4Arith]
    have hlen : (phase45Arith.take 14).length = 14 := by simp [phase45Arith, phase4Arith]
    have hst : arithmeticAt 14 a3 = s3 := rfl
    have it := placed_arith_iterate (phase45Arith.take 14) heapLeafUpdateCode [] ku a3 hhu
    rw [lay, hlen, hst] at it
    exact it
  have hlog2 : (2 ^ d).log2 = d := by rw [Nat.log2_eq_log_two, Nat.log_pow (by decide)]
  rw [hlog2] at hku
  refine ⟨ku + (5 + (kb + 4)), by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
    run1, hrun2, run3, run4]
  refine ⟨by change 14 + s4.pc = 42; rw [pcu], hhu, hheapu, ?_, ?_, ?_⟩
  · intro r h21 h22 hr80
    have h86 : r ≠ 86 := by omega
    exact (nru r h22 hr80).trans (ha3_nr r h21 h22 h86)
  · intro r h63 h80 h81
    exact (rru r h80 h81).trans (by simp [a3, s3, s2, s1, h63])
  · intro addr haddr
    exact hframeu addr haddr

set_option maxHeartbeats 1500000 in
private theorem counterContractCode_correct {n : ℕ} (s : InteractionState)
    (m bk T d edgeUBase edgeVBase table leaf links counterHeapBase treeBase : ℕ)
    (η : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (alive : ℕ → Bool) (u : Fin n) (est : Fin n → ℝ)
    (hpc : s.machine.pc = 0) (hh : s.machine.halted = false) (hd : s.done = false)
    (hle : n ≤ 2 ^ d)
    (h0 : s.machine.nr 0 = 0) (h10 : s.machine.nr 10 = u.val)
    (h108 : s.machine.nr 108 = edgeUBase) (h109 : s.machine.nr 109 = edgeVBase)
    (h113 : s.machine.nr 113 = 2 ^ d) (h114 : s.machine.nr 114 = d)
    (h117 : s.machine.nr 117 = leaf) (h118 : s.machine.nr 118 = links)
    (h120 : s.machine.nr 120 = table) (h133 : s.machine.nr 133 = 1)
    (h135 : s.machine.nr 135 = counterHeapBase)
    (hvalid : ValidActiveTree s.machine.rm treeBase alive d 1)
    (htab : s.machine.nm (table + u.val) = treeBase)
    (htab_lt : table + u.val < counterHeapBase)
    (htree_lt : treeBase + 2 ^ (d + 1) ≤ counterHeapBase)
    (hlinks : ∀ x < 2 ^ d * 2, s.machine.nm (links + x) = x / 2)
    (hsep : links + 2 ^ d * 2 ≤ counterHeapBase)
    (hheap : MaxHeapInv n (2 ^ d) counterHeapBase est s.machine.nm s.machine.rm)
    (hω : ω s.history.2.2.length ∈ Set.Ico (0 : ℝ) 1)
    (hedge : ∀ l ∈ activeTreeLeaves alive d 1,
      let idx := s.machine.nm (leaf + l)
      ∃ (_ : idx < G.length),
      s.machine.nm (edgeUBase + idx) = G[idx].u ∧
      s.machine.nm (edgeVBase + idx) = G[idx].v ∧
      G[idx].u < n ∧ G[idx].v < n ∧
      (G[idx].u = u.val ∨ G[idx].v = u.val) ∧
      leaf + l < counterHeapBase ∧
      edgeUBase + idx < counterHeapBase ∧
      edgeVBase + idx < counterHeapBase) :
    let leaves := activeTreeLeaves alive d 1
    let est1 := Function.update est u 0
    let est' : Fin n → ℝ :=
      match leaves[⌊ω s.history.2.2.length * (leaves.length : ℝ)⌋₊]? with
      | none => est1
      | some l =>
        let e := G.getD (s.machine.nm (leaf + l)) ⟨0, 0, 0, 0⟩
        let other := if e.u = u.val then e.v else e.u
        fun w : Fin n => est1 w + if w.val = other then (leaves.length : ℝ) else 0
    ∃ k ≤ 30 * (d + 1) + 9 * d + 52,
      let t := (onlineStep counterContractCode n m bk T η G dec S ω)^[k] s
      t.machine.pc = 98 ∧ t.machine.halted = false ∧ t.done = false ∧
      t.work = s.work + k ∧
      t.history = (s.history.1, s.history.2.1, s.history.2.2 ++ [ω s.history.2.2.length]) ∧
      t.G = s.G ∧ t.outputs = s.outputs ∧ t.message = s.message ∧
      MaxHeapInv n (2 ^ d) counterHeapBase est' t.machine.nm t.machine.rm ∧
      (∀ r, r ≠ 21 → r ≠ 22 → (r < 60 ∨ (67 ≤ r ∧ (r < 80 ∨ 89 < r))) →
        t.machine.nr r = s.machine.nr r) ∧
      (∀ r, r < 60 ∨ (66 ≤ r ∧ r ≠ 80 ∧ r ≠ 81) → t.machine.rr r = s.machine.rr r) ∧
      (∀ addr, addr < counterHeapBase ∨ counterHeapBase + 2 * 2 ^ d ≤ addr →
        t.machine.nm addr = s.machine.nm addr ∧ t.machine.rm addr = s.machine.rm addr) := by
  dsimp only
  let leaves := activeTreeLeaves alive d 1
  let est1 := Function.update est u 0
  let tail1 : OnlineProgram :=
    (phase2PrefixArith.map (relocateArithmetic 31)).map OnlineInstruction.core ++
    [ .uniform 60
    , .core (.realBranch 65 63 98 39) ] ++
    (rankKernel.map (relocateArithmetic 39)).map OnlineInstruction.core ++
    (phase45Arith.map (relocateArithmetic 56)).map OnlineInstruction.core
  have lay1 : placedOnlineBlock [] phase1Arith tail1 = counterContractCode := by
    have hrel0 : ∀ a : ArithmeticInstruction, relocateArithmetic 0 a = a := by
      intro a; cases a <;> simp [relocateArithmetic]
    simp [placedOnlineBlock, counterContractCode, tail1, hrel0, List.append_assoc]
  have h1 := phase1Arith_correct s.machine d links counterHeapBase u est hpc hh hle
    h0 h10 h113 h118 h135 hlinks hsep hheap
  obtain ⟨k1, hk1, pc1, hh1, hheap1, nr1, rr1, hframe1⟩ := h1
  let m1 := (arithmeticStep phase1Arith)^[k1] s.machine
  have run1 : (onlineStep counterContractCode n m bk T η G dec S ω)^[k1] s =
      { s with machine := arithmeticAt 0 m1, work := s.work + k1 } := by
    have pl := placed_online_iterate [] tail1 phase1Arith n m bk T k1 η G dec S ω s s.machine hd hh1
    rw [lay1] at pl
    simpa [arithmeticAt] using pl
  let s1 := { s with machine := m1, work := s.work + k1 }
  have hs1_eq : { s with machine := arithmeticAt 0 m1, work := s.work + k1 } = s1 := by
    simp [s1, arithmeticAt]
  have hm1_below (addr : ℕ) (ha : addr < counterHeapBase) :
      m1.nm addr = s.machine.nm addr ∧ m1.rm addr = s.machine.rm addr := hframe1 addr (Or.inl ha)
  have hm1_nr (r : ℕ) (h21 : r ≠ 21) (h22 : r ≠ 22) (h80 : r < 80 ∨ 89 < r) :
      m1.nr r = s.machine.nr r := nr1 r h21 h22 h80
  have hm1_rr (r : ℕ) (h63 : r ≠ 63) (h80 : r ≠ 80) (h81 : r ≠ 81) :
      m1.rr r = s.machine.rr r := rr1 r h63 h80 h81
  let before2 : OnlineProgram := phase1Arith.map OnlineInstruction.core
  have hlen2 : before2.length = 31 := by simp [before2, phase1Arith_length]
  let tail2 : OnlineProgram :=
    [ .uniform 60
    , .core (.realBranch 65 63 98 39) ] ++
    (rankKernel.map (relocateArithmetic 39)).map OnlineInstruction.core ++
    (phase45Arith.map (relocateArithmetic 56)).map OnlineInstruction.core
  have lay2 : placedOnlineBlock before2 phase2PrefixArith tail2 = counterContractCode := by
    simp [placedOnlineBlock, counterContractCode, before2, tail2, hlen2, List.append_assoc]
  let a1 := { m1 with pc := 0 }
  have hst2 : { s1 with machine := arithmeticAt 31 a1 } = s1 := by
    have hm1_pc : m1.pc = 31 := pc1
    have ha1_eq : arithmeticAt 31 a1 = m1 := by
      have aux : ∀ x : ArithmeticState, x.pc = 31 → arithmeticAt 31 { x with pc := 0 } = x := by
        rintro ⟨pc, nr, rr, nm, rm, halted⟩ rfl; rfl
      exact aux m1 hm1_pc
    simp [s1, ha1_eq]
  have hp2_0 : m1.nr 0 = 0 := (hm1_nr 0 (by decide) (by decide) (Or.inl (by decide))).trans h0
  have hp2_10 : m1.nr 10 = u.val := (hm1_nr 10 (by decide) (by decide) (Or.inl (by decide))).trans h10
  have hp2_120 : m1.nr 120 = table := (hm1_nr 120 (by decide) (by decide) (Or.inr (by decide))).trans h120
  have hp2_114 : m1.nr 114 = d := (hm1_nr 114 (by decide) (by decide) (Or.inr (by decide))).trans h114
  have hp2_133 : m1.nr 133 = 1 := (hm1_nr 133 (by decide) (by decide) (Or.inr (by decide))).trans h133
  have htab1 : m1.nm (table + u.val) = treeBase :=
    (hm1_below (table + u.val) htab_lt).1.trans htab
  have htree1_lt : treeBase + 1 < counterHeapBase := by
    have hp1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hdeg_rm1 : m1.rm (treeBase + 1) = (leaves.length : ℝ) := by
    rw [(hm1_below (treeBase + 1) (by omega)).2]
    cases d with | zero => exact hvalid | succ _ => exact hvalid.1
  have hm1_hh : m1.halted = false := hh1
  let m2 := { a1 with
    pc := 6
    nr := Function.update (Function.update (Function.update a1.nr 60 treeBase) 61 d) 22 (treeBase + 1)
    rr := Function.update (Function.update a1.rr 65 (leaves.length : ℝ)) 63 0 }
  have run2_arith : (arithmeticStep phase2PrefixArith)^[6] a1 = m2 := by
    simp [Function.iterate_succ_apply', arithmeticStep, phase2PrefixArith, hm1_hh,
      hp2_0, hp2_120, hp2_10, htab1, hp2_114, hp2_133, hdeg_rm1, a1, m2, Function.update_idem]
  have hm2_hh : m2.halted = false := hm1_hh
  have run2 : (onlineStep counterContractCode n m bk T η G dec S ω)^[6] s1 =
      { s1 with machine := arithmeticAt 31 m2, work := s1.work + 6 } := by
    have pl := placed_online_iterate before2 tail2 phase2PrefixArith n m bk T 6 η G dec S ω s1 a1
      hd (by rw [run2_arith]; exact hm2_hh)
    rw [lay2, hlen2, hst2, run2_arith] at pl
    exact pl
  let s2 := { s1 with machine := arithmeticAt 31 m2, work := s1.work + 6 }
  have hs2_pc : s2.machine.pc = 37 := by simp [s2, arithmeticAt, m2]
  have hs2_hh : s2.machine.halted = false := hm2_hh
  have hs2_hd : s2.done = false := hd
  have hs2_hist : s2.history = s.history := rfl
  have h37 : counterContractCode[37]? = some (.uniform 60) := by
    rw [counterContractCode, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by simp [phase1Arith_length, phase2PrefixArith_length])]
    simp [phase1Arith_length, phase2PrefixArith_length]
  have h38 : counterContractCode[38]? = some (.core (.realBranch 65 63 98 39)) := by
    rw [counterContractCode, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by simp [phase1Arith_length, phase2PrefixArith_length])]
    simp [phase1Arith_length, phase2PrefixArith_length]
  let draw := ω s.history.2.2.length
  let m3 := { arithmeticAt 31 m2 with
    pc := 38
    rr := Function.update m2.rr 60 draw }
  let s3 := { s2 with
    machine := m3
    work := s2.work + 1
    history := (s.history.1, s.history.2.1, s.history.2.2 ++ [draw]) }
  have run3 : onlineStep counterContractCode n m bk T η G dec S ω s2 = s3 := by
    simp [onlineStep, hd, hm1_hh, h37, s3, m3, s2, s1, arithmeticAt, m2, a1, draw]
  by_cases hnil : leaves = []
  · have hdeg0 : m3.rr 65 ≤ m3.rr 63 := by
      simp [m3, m2, hnil]
    let m4 := { m3 with pc := 98 }
    let s4 := { s3 with machine := m4, work := s3.work + 1 }
    have run4 : onlineStep counterContractCode n m bk T η G dec S ω s3 = s4 := by
      have hcore38 : (counterContractCode.map fun ins => match ins with | .core op => op | _ => .halt)[38]? =
          some (.realBranch 65 63 98 39) := by
        rw [List.getElem?_map, h38]; rfl
      have hm3_pc : m3.pc = 38 := rfl
      have hm3_hh : m3.halted = false := hm2_hh
      simp [onlineStep, s3, s2, s1, hm3_hh, hm3_pc, hd, h38, arithmeticStep, hcore38, hdeg0, s4, m4]
    refine ⟨1 + (1 + (6 + k1)), by omega, ?_⟩
    have hcomp : (onlineStep counterContractCode n m bk T η G dec S ω)^[1 + (1 + (6 + k1))] s = s4 := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
      simp only [Function.iterate_one]
      rw [run1, hs1_eq, run2, run3, run4]
    rw [hcomp]
    have hest : leaves[⌊draw * (leaves.length : ℝ)⌋₊]? = none := by simp [hnil]
    rw [hest]
    dsimp only
    refine ⟨rfl, hm2_hh, hd, by dsimp [s4, s3, s2, s1]; omega, rfl, rfl, rfl, rfl,
      hheap1, ?_, ?_, hframe1⟩
    · intro r h21 h22 hr
      have hr60 : r ≠ 60 := by omega
      have hr61 : r ≠ 61 := by omega
      have h80 : r < 80 ∨ 89 < r := by omega
      change m2.nr r = s.machine.nr r
      simp [m2, a1, hr60, hr61, h22, hm1_nr r h21 h22 h80]
    · intro r hr
      have hr60 : r ≠ 60 := by omega
      have hr63 : r ≠ 63 := by omega
      have hr65 : r ≠ 65 := by omega
      have hr80 : r ≠ 80 := by omega
      have hr81 : r ≠ 81 := by omega
      change Function.update m2.rr 60 draw r = s.machine.rr r
      simp [hr60, m2, a1, hr63, hr65, hm1_rr r hr63 hr80 hr81]
  · have hpos_len : 0 < (leaves.length : ℝ) := by
      have : 0 < leaves.length := by
        cases hlv : leaves with
        | nil => exact (hnil hlv).elim
        | cons _ _ => simp
      exact_mod_cast this
    have hdeg_pos : ¬ m3.rr 65 ≤ m3.rr 63 := by
      simp only [m3, m2, Function.update_apply, not_le]
      exact hpos_len
    let m4 := { m3 with pc := 39 }
    let s4 := { s3 with machine := m4, work := s3.work + 1 }
    have run4 : onlineStep counterContractCode n m bk T η G dec S ω s3 = s4 := by
      have hcore38 : (counterContractCode.map fun ins => match ins with | .core op => op | _ => .halt)[38]? =
          some (.realBranch 65 63 98 39) := by
        rw [List.getElem?_map, h38]; rfl
      have hm3_pc : m3.pc = 38 := rfl
      have hm3_hh : m3.halted = false := hm2_hh
      simp [onlineStep, s3, s2, s1, hm3_hh, hm3_pc, hd, h38, arithmeticStep, hcore38, hdeg_pos, s4, m4]
    let before3 : OnlineProgram :=
      phase1Arith.map OnlineInstruction.core ++
      (phase2PrefixArith.map (relocateArithmetic 31)).map OnlineInstruction.core ++
      [ .uniform 60, .core (.realBranch 65 63 98 39) ]
    have hlen3 : before3.length = 39 := by
      simp [before3, phase1Arith_length, phase2PrefixArith_length]
    let tail3 : OnlineProgram :=
      (phase45Arith.map (relocateArithmetic 56)).map OnlineInstruction.core
    have lay3 : placedOnlineBlock before3 rankKernel tail3 = counterContractCode := by
      rw [placedOnlineBlock, hlen3]
      simp [counterContractCode, before3, tail3, List.map_map, Function.comp_def, List.append_assoc]
    let a4 := { m4 with pc := 0 }
    have ha4_60 : a4.nr 60 = treeBase := by simp [a4, m4, m3, arithmeticAt, m2]
    have ha4_61 : a4.nr 61 = d := by simp [a4, m4, m3, arithmeticAt, m2]
    have ha4_rr60 : a4.rr 60 = draw := by simp [a4, m4, m3]
    have ha4_tree : ValidActiveTree a4.rm treeBase alive d 1 := by
      refine validActiveTree_congr_below d 1 hvalid ?_
      intro x hx
      have hlt_x : treeBase + x < counterHeapBase := by
        have hx2 : x < 2 ^ (d + 1) := by rw [pow_succ']; omega
        omega
      exact (hm1_below (treeBase + x) hlt_x).2
    have hrk := rankKernel_correct a4 treeBase d draw alive rfl hm2_hh ha4_60 ha4_61 ha4_rr60 hω ha4_tree hnil
    obtain ⟨hl_spec, pcrk, hhrk, nmrk, rmrk⟩ := hrk
    let m5 := (arithmeticStep rankKernel)^[9 * d + 7] a4
    have run5 : (onlineStep counterContractCode n m bk T η G dec S ω)^[9 * d + 7] s4 =
        { s4 with machine := arithmeticAt 39 m5, work := s4.work + (9 * d + 7) } := by
      have pl := placed_online_iterate before3 tail3 rankKernel n m bk T (9 * d + 7)
        η G dec S ω s4 a4 hd hhrk
      have hst3 : { s4 with machine := arithmeticAt 39 a4 } = s4 := by
        have hm4_pc : m4.pc = 39 := rfl
        have ha4_eq : arithmeticAt 39 a4 = m4 := by
          have aux : ∀ x : ArithmeticState, x.pc = 39 → arithmeticAt 39 { x with pc := 0 } = x := by
            rintro ⟨pc, nr, rr, nm, rm, halted⟩ rfl; rfl
          exact aux m4 hm4_pc
        simp [s4, ha4_eq]
      rw [lay3, hlen3, hst3] at pl
      exact pl
    have hrk_fr := rankKernel_nr_rr_frame (9 * d + 7) a4
    let l := m5.nr 62
    have hl_mem : l ∈ leaves := List.mem_of_getElem? hl_spec
    obtain ⟨hidx_lt, hU_s, hV_s, hu_lt, hv_lt, hinc, hl_c, hu_c, hv_c⟩ := hedge l hl_mem
    let idx := s.machine.nm (leaf + l)
    let before4 : OnlineProgram := before3 ++ (rankKernel.map (relocateArithmetic 39)).map OnlineInstruction.core
    have hlen4 : before4.length = 56 := by
      simp [before4, hlen3, rankKernel_length']
    have lay4 : placedOnlineBlock before4 phase45Arith [] = counterContractCode := by
      rw [placedOnlineBlock, hlen4]
      simp [counterContractCode, before4, before3, List.map_map, Function.comp_def, List.append_assoc]
    let s5 := { s4 with machine := arithmeticAt 39 m5, work := s4.work + (9 * d + 7) }
    let a5 := { m5 with pc := 0 }
    have ha5_nm : a5.nm = m1.nm := by
      change m5.nm = m1.nm
      rw [nmrk]
      rfl
    have ha5_rm : a5.rm = m1.rm := by
      change m5.rm = m1.rm
      rw [rmrk]
      rfl
    have ha5_nr (r : ℕ) (h22 : r ≠ 22) (hr60 : r < 60 ∨ 67 ≤ r) : a5.nr r = m1.nr r := by
      change m5.nr r = m1.nr r
      have hr61 : r < 61 ∨ 67 ≤ r := by omega
      rw [hrk_fr.1 r hr61]
      have h60 : r ≠ 60 := by omega
      have h61' : r ≠ 61 := by omega
      simp [a4, m4, m3, arithmeticAt, m2, a1, h60, h61', h22]
    have ha5_rr (r : ℕ) (h60 : r ≠ 60) (h61 : r ≠ 61) (h62 : r ≠ 62) (h63 : r ≠ 63) (h65 : r ≠ 65) :
        a5.rr r = m1.rr r := by
      change m5.rr r = m1.rr r
      rw [hrk_fr.2.1 r h61 h62]
      simp [a4, m4, m3, arithmeticAt, m2, a1, h60, h63, h65]
    have ha5_0 : a5.nr 0 = 0 := (ha5_nr 0 (by decide) (Or.inl (by decide))).trans
      ((hm1_nr 0 (by decide) (by decide) (Or.inl (by decide))).trans h0)
    have ha5_10 : a5.nr 10 = u.val := (ha5_nr 10 (by decide) (Or.inl (by decide))).trans hp2_10
    have ha5_108 : a5.nr 108 = edgeUBase := (ha5_nr 108 (by decide) (Or.inr (by decide))).trans
      ((hm1_nr 108 (by decide) (by decide) (Or.inr (by decide))).trans h108)
    have ha5_109 : a5.nr 109 = edgeVBase := (ha5_nr 109 (by decide) (Or.inr (by decide))).trans
      ((hm1_nr 109 (by decide) (by decide) (Or.inr (by decide))).trans h109)
    have ha5_113 : a5.nr 113 = 2 ^ d := (ha5_nr 113 (by decide) (Or.inr (by decide))).trans
      ((hm1_nr 113 (by decide) (by decide) (Or.inr (by decide))).trans h113)
    have ha5_117 : a5.nr 117 = leaf := (ha5_nr 117 (by decide) (Or.inr (by decide))).trans
      ((hm1_nr 117 (by decide) (by decide) (Or.inr (by decide))).trans h117)
    have ha5_118 : a5.nr 118 = links := (ha5_nr 118 (by decide) (Or.inr (by decide))).trans
      ((hm1_nr 118 (by decide) (by decide) (Or.inr (by decide))).trans h118)
    have ha5_135 : a5.nr 135 = counterHeapBase := (ha5_nr 135 (by decide) (Or.inr (by decide))).trans
      ((hm1_nr 135 (by decide) (by decide) (Or.inr (by decide))).trans h135)
    have ha5_rr65 : a5.rr 65 = (leaves.length : ℝ) := by
      change m5.rr 65 = _
      rw [hrk_fr.2.1 65 (by decide) (by decide)]
      simp [a4, m4, m3, m2]
    have ha5_idx : a5.nm (leaf + l) = idx := by
      rw [ha5_nm]; exact (hm1_below (leaf + l) hl_c).1
    have ha5_U : a5.nm (edgeUBase + idx) = G[idx].u := by
      rw [ha5_nm]; exact (hm1_below (edgeUBase + idx) hu_c).1.trans hU_s
    have ha5_V : a5.nm (edgeVBase + idx) = G[idx].v := by
      rw [ha5_nm]; exact (hm1_below (edgeVBase + idx) hv_c).1.trans hV_s
    have ha5_links : ∀ x < 2 ^ d * 2, a5.nm (links + x) = x / 2 := by
      intro x hx
      rw [ha5_nm]
      exact (hm1_below (links + x) (by omega)).1.trans (hlinks x hx)
    have ha5_heap : MaxHeapInv n (2 ^ d) counterHeapBase est1 a5.nm a5.rm := by
      rw [ha5_nm, ha5_rm]; exact hheap1
    obtain ⟨k6, hk6, pc6, hh6, hheap6, nr6, rr6, hframe6⟩ :=
      phase45Arith_correct a5 G d edgeUBase edgeVBase leaf links counterHeapBase idx u
        (leaves.length : ℝ) l est1 rfl hhrk hle ha5_0 ha5_10 rfl ha5_108 ha5_109
        ha5_113 ha5_117 ha5_118 ha5_135 ha5_rr65 ha5_idx hidx_lt ha5_U ha5_V hinc
        hu_lt hv_lt ha5_links hsep ha5_heap
    let m6 := (arithmeticStep phase45Arith)^[k6] a5
    have run6 : (onlineStep counterContractCode n m bk T η G dec S ω)^[k6] s5 =
        { s5 with machine := arithmeticAt 56 m6, work := s5.work + k6 } := by
      have pl := placed_online_iterate before4 [] phase45Arith n m bk T k6 η G dec S ω s5 a5 hd hh6
      have hst4 : { s5 with machine := arithmeticAt 56 a5 } = s5 := by
        have hm5_pc : m5.pc = 17 := pcrk
        have ha5_eq : arithmeticAt 56 a5 = arithmeticAt 39 m5 := by
          have aux : ∀ x : ArithmeticState, x.pc = 17 →
              arithmeticAt 56 { x with pc := 0 } = arithmeticAt 39 x := by
            rintro ⟨pc, nr, rr, nm, rm, halted⟩ rfl; rfl
          exact aux m5 hm5_pc
        simp [s5, ha5_eq]
      rw [lay4, hlen4, hst4] at pl
      exact pl
    refine ⟨k6 + ((9 * d + 7) + (1 + (1 + (6 + k1)))), by omega, ?_⟩
    have hcomp : (onlineStep counterContractCode n m bk T η G dec S ω)^[k6 + ((9 * d + 7) + (1 + (1 + (6 + k1))))] s =
        { s5 with machine := arithmeticAt 56 m6, work := s5.work + k6 } := by
      rw [Function.iterate_add_apply _ k6, Function.iterate_add_apply _ (9 * d + 7),
        Function.iterate_add_apply _ 1, Function.iterate_add_apply _ 1,
        Function.iterate_add_apply _ 6]
      simp only [Function.iterate_one]
      rw [run1, hs1_eq, run2, run3, run4, run5, run6]
    rw [hcomp]
    let e := G[idx]
    let other : Fin n := if h : e.u = u.val then ⟨e.v, hv_lt⟩ else ⟨e.u, hu_lt⟩
    have hest : (match leaves[⌊draw * (leaves.length : ℝ)⌋₊]? with
        | none => est1
        | some l' =>
          let e' := G.getD (s.machine.nm (leaf + l')) ⟨0, 0, 0, 0⟩
          let other' := if e'.u = u.val then e'.v else e'.u
          fun w : Fin n => est1 w + if w.val = other' then (leaves.length : ℝ) else 0) =
        Function.update est1 other (est1 other + (leaves.length : ℝ)) := by
      rw [hl_spec]
      dsimp only
      have hidx_eq : s.machine.nm (leaf + ((arithmeticStep rankKernel)^[9 * d + 7] a4).nr 62) = idx := rfl
      have hgetD : G.getD idx ⟨0, 0, 0, 0⟩ = e := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
      rw [hidx_eq, hgetD]
      have hoth : other.val = (if e.u = u.val then e.v else e.u) := by
        dsimp [other]; split_ifs <;> rfl
      funext w
      by_cases hw : w = other
      · subst hw
        simp only [Function.update_self, hoth, ↓reduceIte]
      · have hval : w.val ≠ (if e.u = u.val then e.v else e.u) :=
          fun hwe => hw (Fin.ext (hwe.trans hoth.symm))
        simp only [Function.update_of_ne hw, hval, ↓reduceIte, add_zero]
    rw [hest]
    refine ⟨by change 56 + m6.pc = 98; rw [pc6], hh6, hd,
      by dsimp [s5, s4, s3, s2, s1]; omega, rfl, rfl, rfl, rfl, hheap6, ?_, ?_, ?_⟩
    · intro r h21 h22 hr
      have hr80 : r < 80 ∨ 89 < r := by omega
      have hr60 : r < 60 ∨ 67 ≤ r := by omega
      exact (nr6 r h21 h22 hr80).trans ((ha5_nr r h22 hr60).trans (hm1_nr r h21 h22 hr80))
    · intro r hr
      have h60 : r ≠ 60 := by omega
      have h61 : r ≠ 61 := by omega
      have h62 : r ≠ 62 := by omega
      have h63 : r ≠ 63 := by omega
      have h65 : r ≠ 65 := by omega
      have h80 : r ≠ 80 := by omega
      have h81 : r ≠ 81 := by omega
      exact (rr6 r h63 h80 h81).trans ((ha5_rr r h60 h61 h62 h63 h65).trans (hm1_rr r h63 h80 h81))
    · intro addr haddr
      have hf6 := hframe6 addr haddr
      have hf1 := hframe1 addr haddr
      change m6.nm addr = a5.nm addr ∧ m6.rm addr = a5.rm addr at hf6
      dsimp only [arithmeticAt]
      rw [hf6.1, hf6.2, ha5_nm, ha5_rm]
      exact hf1

end AdaptiveRefresh.Main.RAMImplementation

end

section

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem update_two_targets {n : ℕ} (score target : Fin n → ℝ) (u v : Fin n) :
    let score' := Function.update (Function.update score u (target u)) v (target v)
    score' u = target u ∧ score' v = target v ∧
      ∀ w : Fin n, score w = target w → score' w = target w := by
  intro score'
  refine ⟨?_, ?_, ?_⟩
  · by_cases huv : u = v
    · subst huv; simp [score']
    · simp [score', Function.update_of_ne huv]
  · simp [score']
  · intro w hw
    by_cases hwv : w = v
    · subst hwv; simp [score']
    · by_cases hwu : w = u
      · subst hwu; simp [score', Function.update_of_ne hwv]
      · simp [score', Function.update_of_ne hwv, Function.update_of_ne hwu, hw]

private theorem arithmeticAt_eq_of_pc (off : ℕ) (x : ArithmeticState) (hx : x.pc = off) :
    arithmeticAt off { x with pc := 0 } = x := by
  rcases x with ⟨pc, nr, rr, nm, rm, halted⟩
  simp [arithmeticAt] at hx ⊢
  exact hx.symm

private theorem worklistDegreeUpdateCode_length : worklistDegreeUpdateCode.length = 134 := by
  simp [worklistDegreeUpdateCode, wPre1, wMid, wSuf2, degreeVertexUpdateCode_length]

private theorem worklist_lay1 :
    placedArithBlock wPre1 degreeVertexUpdateCode
      (wMid.map (relocateArithmetic 68) ++ degreeVertexUpdateCode.map (relocateArithmetic 70) ++ wSuf2) =
      worklistDegreeUpdateCode := by
  simp [placedArithBlock, worklistDegreeUpdateCode, wPre1, List.append_assoc]

private theorem worklist_lay2 :
    placedArithBlock (wPre1 ++ degreeVertexUpdateCode.map (relocateArithmetic 6) ++
        wMid.map (relocateArithmetic 68))
      degreeVertexUpdateCode wSuf2 = worklistDegreeUpdateCode := by
  have hlen : (wPre1 ++ degreeVertexUpdateCode.map (relocateArithmetic 6) ++
      wMid.map (relocateArithmetic 68)).length = 70 := by
    simp [wPre1, wMid, degreeVertexUpdateCode_length]
  rw [placedArithBlock, hlen]
  simp [worklistDegreeUpdateCode, List.append_assoc]

set_option maxHeartbeats 1500000 in
private theorem worklistDegreeUpdateCode_correct {n : ℕ} (s : ArithmeticState) (G : Graph)
    (d degHBase edgeUBase edgeVBase halfEdgeIdxBase links table base cur stop rem : ℕ)
    (invWeight thresh : ℝ) (degH degG : Fin n → ℝ) (score : Fin n → ℝ)
    (hc : cur + rem = stop) (hp : s.pc = 0) (hh : s.halted = false) (hle : n ≤ 2 ^ d)
    (h0 : s.nr 0 = 0) (h103 : s.nr 103 = degHBase) (h108 : s.nr 108 = edgeUBase)
    (h109 : s.nr 109 = edgeVBase) (h110 : s.nr 110 = halfEdgeIdxBase)
    (h113 : s.nr 113 = 2 ^ d) (h114 : s.nr 114 = d) (h118 : s.nr 118 = links)
    (h120 : s.nr 120 = table) (h133 : s.nr 133 = 1) (h136 : s.nr 136 = base)
    (h147 : s.nr 147 = stop) (h148 : s.nr 148 = cur)
    (h20 : s.rr 20 = invWeight) (h141 : s.rr 141 = thresh)
    (hsepDeg : ∀ v : Fin n, degHBase + v.val < base)
    (hsepTab : ∀ v : Fin n, table + v.val < base ∧ s.nm (table + v.val) + 1 < base)
    (hcount : ∀ v : Fin n, s.nm (degHBase + v.val) < 2 ^ (d + 1) ∧
      (s.nm (degHBase + v.val) : ℝ) * invWeight = degH v)
    (hdegG : ∀ v : Fin n, s.rm (s.nm (table + v.val) + 1) = degG v)
    (hlinks : ∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2)
    (hsep : links + 2 ^ d * 2 ≤ base)
    (hcur : base + 2 * 2 ^ d ≤ cur)
    (hedge : ∀ i, cur ≤ i → i < stop →
      let h := s.nm i
      let idx := s.nm (halfEdgeIdxBase + h)
      ∃ (_ : idx < G.length),
        s.nm (edgeUBase + idx) = G[idx].u ∧
        s.nm (edgeVBase + idx) = G[idx].v ∧
        G[idx].u < n ∧ G[idx].v < n ∧
        halfEdgeIdxBase + h < base ∧
        edgeUBase + idx < base ∧
        edgeVBase + idx < base)
    (hheap : MaxHeapInv n (2 ^ d) base score s.nm s.rm) :
    let target : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
    ∃ k ≤ (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * rem + 1,
      ∃ score' : Fin n → ℝ,
      let t := (arithmeticStep worklistDegreeUpdateCode)^[k] s
      t.pc = 134 ∧ t.halted = false ∧
      MaxHeapInv n (2 ^ d) base score' t.nm t.rm ∧
      (∀ v : Fin n, (∃ i, cur ≤ i ∧ i < stop ∧
        let idx := s.nm (halfEdgeIdxBase + s.nm i)
        (G.getD idx ⟨0, 0, 0, 0⟩).u = v.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = v.val) →
          score' v = target v) ∧
      (∀ v : Fin n, score v = target v → score' v = target v) ∧
      (∀ r, (r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 14 → r ≠ 148 → r ≠ 149 → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base ∨ base + 2 * 2 ^ d ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  dsimp only
  induction rem generalizing s cur score with
  | zero =>
    have hle_sc : stop ≤ cur := by omega
    refine ⟨1, by omega, score, ?_⟩
    have f0 : worklistDegreeUpdateCode[0]? = some (.natBranch 147 148 134 1) := rfl
    simp [Function.iterate_one, arithmeticStep, f0, hp, hh, h147, h148, hle_sc]
    exact ⟨hheap, fun v i hi1 hi2 _ => by omega⟩
  | succ rem ih =>
    have hlt_cs : cur < stop := by omega
    have hnot_sc : ¬ stop ≤ cur := by omega
    obtain ⟨hidx_lt, hU_s, hV_s, hu_lt, hv_lt, hhi_b, hu_b, hv_b⟩ := hedge cur le_rfl hlt_cs
    let h := s.nm cur
    let idx := s.nm (halfEdgeIdxBase + h)
    let u_e : Fin n := ⟨G[idx].u, hu_lt⟩
    let v_e : Fin n := ⟨G[idx].v, hv_lt⟩
    let f0 : worklistDegreeUpdateCode[0]? = some (.natBranch 147 148 134 1) := rfl
    have f1 : worklistDegreeUpdateCode[1]? = some (.natLoad 149 148) := rfl
    have f2 : worklistDegreeUpdateCode[2]? = some (.natAdd 149 110 149) := rfl
    have f3 : worklistDegreeUpdateCode[3]? = some (.natLoad 149 149) := rfl
    have f4 : worklistDegreeUpdateCode[4]? = some (.natAdd 21 108 149) := rfl
    have f5 : worklistDegreeUpdateCode[5]? = some (.natLoad 21 21) := rfl
    let s1 := { s with
      pc := 6
      nr := Function.update (Function.update s.nr 149 idx) 21 u_e.val }
    have run1 : (arithmeticStep worklistDegreeUpdateCode)^[6] s = s1 := by
      simp [Function.iterate_succ_apply', arithmeticStep, f0, f1, f2, f3, f4, f5, hp, hh,
        h147, h148, hnot_sc, h110, h, idx, h108, hU_s, u_e, s1, Function.update_idem]
    let a1 := { s1 with pc := 0 }
    have ha1_nr (r : ℕ) (h21 : r ≠ 21) (h149 : r ≠ 149) : a1.nr r = s.nr r := by
      change s1.nr r = s.nr r
      simp [s1, h21, h149]
    have hdu := degreeVertexUpdateCode_correct a1 d degHBase links table base invWeight thresh
      (degH u_e) (degG u_e) u_e score rfl hh hle
      ((ha1_nr 0 (by decide) (by decide)).trans h0)
      (by simp [a1, s1])
      ((ha1_nr 103 (by decide) (by decide)).trans h103)
      ((ha1_nr 113 (by decide) (by decide)).trans h113)
      ((ha1_nr 114 (by decide) (by decide)).trans h114)
      ((ha1_nr 118 (by decide) (by decide)).trans h118)
      ((ha1_nr 120 (by decide) (by decide)).trans h120)
      ((ha1_nr 133 (by decide) (by decide)).trans h133)
      ((ha1_nr 136 (by decide) (by decide)).trans h136)
      h20 h141 (hcount u_e) (hdegG u_e) hlinks hsep hheap
    obtain ⟨ku, hku, pcu, hhu, hheapu, nru, rru, hframeu⟩ := hdu
    let m2 := (arithmeticStep degreeVertexUpdateCode)^[ku] a1
    have run2 : (arithmeticStep worklistDegreeUpdateCode)^[ku] s1 = arithmeticAt 6 m2 := by
      have hlen1 : wPre1.length = 6 := rfl
      have hst1 : arithmeticAt 6 a1 = s1 := arithmeticAt_eq_of_pc 6 s1 rfl
      have pl := placed_arith_iterate wPre1 degreeVertexUpdateCode
        (wMid.map (relocateArithmetic 68) ++ degreeVertexUpdateCode.map (relocateArithmetic 70) ++ wSuf2)
        ku a1 hhu
      rw [worklist_lay1, hlen1, hst1] at pl
      exact pl
    let s2 := arithmeticAt 6 m2
    have hs2_pc : s2.pc = 68 := by change 6 + m2.pc = 68; rw [pcu]
    have hs2_hh : s2.halted = false := hhu
    have hs2_nr (r : ℕ) (hr : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (h14 : r ≠ 14) (h149 : r ≠ 149) :
        s2.nr r = s.nr r := by
      change m2.nr r = s.nr r
      have h21 : r ≠ 21 := by rcases hr with h' | h' <;> omega
      exact (nru r hr h14).trans (ha1_nr r h21 h149)
    have hs2_rr (r : ℕ) (a : r ≠ 60) (b : r ≠ 61) (c : r ≠ 62) (d' : r ≠ 63) (e' : r ≠ 64)
        (f' : r ≠ 80) (g' : r ≠ 81) : s2.rr r = s.rr r := rru r a b c d' e' f' g'
    have hs2_frame (addr : ℕ) (ha : addr < base ∨ base + 2 * 2 ^ d ≤ addr) :
        s2.nm addr = s.nm addr ∧ s2.rm addr = s.rm addr := hframeu addr ha
    have f68 : worklistDegreeUpdateCode[68]? = some (.natAdd 21 109 149) := rfl
    have f69 : worklistDegreeUpdateCode[69]? = some (.natLoad 21 21) := rfl
    have hs2_149 : s2.nr 149 = idx := by
      change m2.nr 149 = idx
      have hn := nru 149 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)
      rw [hn]
      simp [a1, s1]
    have hs2_109 : s2.nr 109 = edgeVBase := (hs2_nr 109 (Or.inr ⟨by decide, Or.inr (by decide)⟩)
      (by decide) (by decide)).trans h109
    have hs2_V : s2.nm (edgeVBase + idx) = v_e.val := by
      rw [(hs2_frame (edgeVBase + idx) (Or.inl hv_b)).1]
      exact hV_s
    let s3 := { s2 with pc := 70, nr := Function.update s2.nr 21 v_e.val }
    have run3 : (arithmeticStep worklistDegreeUpdateCode)^[2] s2 = s3 := by
      simp [Function.iterate_succ_apply', arithmeticStep, f68, f69, hs2_pc, hs2_hh,
        hs2_109, hs2_149, hs2_V, s3]
    let a3 := { s3 with pc := 0 }
    let target : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
    let scoreU := Function.update score u_e (target u_e)
    have ha3_nr (r : ℕ) (h21 : r ≠ 21) : a3.nr r = s2.nr r := by
      change s3.nr r = s2.nr r
      simp [s3, h21]
    have ha3_nm : a3.nm = s2.nm := rfl
    have ha3_rm : a3.rm = s2.rm := rfl
    have hdv := degreeVertexUpdateCode_correct a3 d degHBase links table base invWeight thresh
      (degH v_e) (degG v_e) v_e scoreU rfl hs2_hh hle
      ((ha3_nr 0 (by decide)).trans ((hs2_nr 0 (Or.inl (by decide)) (by decide) (by decide)).trans h0))
      (by simp [a3, s3])
      ((ha3_nr 103 (by decide)).trans ((hs2_nr 103 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h103))
      ((ha3_nr 113 (by decide)).trans ((hs2_nr 113 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h113))
      ((ha3_nr 114 (by decide)).trans ((hs2_nr 114 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h114))
      ((ha3_nr 118 (by decide)).trans ((hs2_nr 118 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h118))
      ((ha3_nr 120 (by decide)).trans ((hs2_nr 120 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h120))
      ((ha3_nr 133 (by decide)).trans ((hs2_nr 133 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h133))
      ((ha3_nr 136 (by decide)).trans ((hs2_nr 136 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h136))
      ((hs2_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
      ((hs2_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h141)
      ⟨by rw [ha3_nm, (hs2_frame _ (Or.inl (hsepDeg v_e))).1]; exact (hcount v_e).1,
        by rw [ha3_nm, (hs2_frame _ (Or.inl (hsepDeg v_e))).1]; exact (hcount v_e).2⟩
      (by
        rw [ha3_nm, ha3_rm, (hs2_frame (table + v_e.val) (Or.inl (hsepTab v_e).1)).1,
          (hs2_frame (s.nm (table + v_e.val) + 1) (Or.inl (hsepTab v_e).2)).2]
        exact hdegG v_e)
      (fun x hx => by
        rw [ha3_nm, (hs2_frame (links + x) (Or.inl (by omega))).1]
        exact hlinks x hx)
      hsep
      (by rw [ha3_nm, ha3_rm]; exact hheapu)
    obtain ⟨kv, hkv, pcv, hhv, hheapv, nrv, rrv, hframev⟩ := hdv
    let m4 := (arithmeticStep degreeVertexUpdateCode)^[kv] a3
    have run4 : (arithmeticStep worklistDegreeUpdateCode)^[kv] s3 = arithmeticAt 70 m4 := by
      have hlenL : (wPre1 ++ degreeVertexUpdateCode.map (relocateArithmetic 6) ++
          wMid.map (relocateArithmetic 68)).length = 70 := by
        simp [wPre1, wMid, degreeVertexUpdateCode_length]
      have hst3 : arithmeticAt 70 a3 = s3 := arithmeticAt_eq_of_pc 70 s3 rfl
      have pl := placed_arith_iterate
        (wPre1 ++ degreeVertexUpdateCode.map (relocateArithmetic 6) ++ wMid.map (relocateArithmetic 68))
        degreeVertexUpdateCode wSuf2 kv a3 hhv
      rw [worklist_lay2, hlenL, hst3] at pl
      exact pl
    let s4 := arithmeticAt 70 m4
    have hs4_pc : s4.pc = 132 := by change 70 + m4.pc = 132; rw [pcv]
    have hs4_hh : s4.halted = false := hhv
    have hs4_nr (r : ℕ) (hr : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (h14 : r ≠ 14) (h149 : r ≠ 149) :
        s4.nr r = s.nr r := by
      change m4.nr r = s.nr r
      have h21 : r ≠ 21 := by rcases hr with h' | h' <;> omega
      exact (nrv r hr h14).trans ((ha3_nr r h21).trans (hs2_nr r hr h14 h149))
    have hs4_rr (r : ℕ) (a : r ≠ 60) (b : r ≠ 61) (c : r ≠ 62) (d' : r ≠ 63) (e' : r ≠ 64)
        (f' : r ≠ 80) (g' : r ≠ 81) : s4.rr r = s.rr r :=
      (rrv r a b c d' e' f' g').trans (hs2_rr r a b c d' e' f' g')
    have hs4_frame (addr : ℕ) (ha : addr < base ∨ base + 2 * 2 ^ d ≤ addr) :
        s4.nm addr = s.nm addr ∧ s4.rm addr = s.rm addr := by
      have hf4 := hframev addr ha
      have hf2 := hs2_frame addr ha
      change m4.nm addr = a3.nm addr ∧ m4.rm addr = a3.rm addr at hf4
      dsimp only [s4, arithmeticAt]
      rw [hf4.1, hf4.2, ha3_nm, ha3_rm]
      exact hf2
    have f132 : worklistDegreeUpdateCode[132]? = some (.natAdd 148 148 133) := rfl
    have f133 : worklistDegreeUpdateCode[133]? = some (.jump 0) := rfl
    have hs4_148 : s4.nr 148 = cur := (hs4_nr 148 (Or.inr ⟨by decide, Or.inr (by decide)⟩)
      (by decide) (by decide)).trans h148
    have hs4_133 : s4.nr 133 = 1 := (hs4_nr 133 (Or.inr ⟨by decide, Or.inr (by decide)⟩)
      (by decide) (by decide)).trans h133
    let s5 := { s4 with pc := 0, nr := Function.update s4.nr 148 (cur + 1) }
    have run5 : (arithmeticStep worklistDegreeUpdateCode)^[2] s4 = s5 := by
      simp [Function.iterate_succ_apply', arithmeticStep, f132, f133, hs4_pc, hs4_hh,
        hs4_148, hs4_133, s5]
    have hs5_nr (r : ℕ) (hr : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (h14 : r ≠ 14)
        (h148 : r ≠ 148) (h149 : r ≠ 149) : s5.nr r = s.nr r := by
      change (Function.update s4.nr 148 (cur + 1)) r = s.nr r
      rw [Function.update_of_ne h148]
      exact hs4_nr r hr h14 h149
    let scoreUV := Function.update scoreU v_e (target v_e)
    have hrec := ih s5 (cur + 1) scoreUV (by omega) rfl hs4_hh
      ((hs5_nr 0 (Or.inl (by decide)) (by decide) (by decide) (by decide)).trans h0)
      ((hs5_nr 103 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h103)
      ((hs5_nr 108 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h108)
      ((hs5_nr 109 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h109)
      ((hs5_nr 110 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h110)
      ((hs5_nr 113 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h113)
      ((hs5_nr 114 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h114)
      ((hs5_nr 118 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h118)
      ((hs5_nr 120 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h120)
      ((hs5_nr 133 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h133)
      ((hs5_nr 136 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h136)
      ((hs5_nr 147 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h147)
      (by simp [s5])
      ((hs4_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
      ((hs4_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h141)
      (fun v => ⟨(hsepTab v).1, by rw [(hs4_frame _ (Or.inl (hsepTab v).1)).1]; exact (hsepTab v).2⟩)
      (fun v => ⟨by rw [(hs4_frame _ (Or.inl (hsepDeg v))).1]; exact (hcount v).1,
        by rw [(hs4_frame _ (Or.inl (hsepDeg v))).1]; exact (hcount v).2⟩)
      (fun v => by
        rw [(hs4_frame (table + v.val) (Or.inl (hsepTab v).1)).1,
          (hs4_frame (s.nm (table + v.val) + 1) (Or.inl (hsepTab v).2)).2]
        exact hdegG v)
      (fun x hx => by
        rw [(hs4_frame (links + x) (Or.inl (by omega))).1]
        exact hlinks x hx)
      (by omega)
      (fun i hi1 hi2 => by
        have hnm_i : s5.nm i = s.nm i := (hs4_frame i (Or.inr (by omega))).1
        have h_b : halfEdgeIdxBase + s.nm i < base := (hedge i (by omega) hi2).2.2.2.2.2.1
        have hnm_idx : s5.nm (halfEdgeIdxBase + s5.nm i) = s.nm (halfEdgeIdxBase + s.nm i) := by
          rw [hnm_i]; exact (hs4_frame _ (Or.inl h_b)).1
        obtain ⟨hli, hUi, hVi, hui, hvi, hbi1, hbi2, hbi3⟩ := hedge i (by omega) hi2
        refine ⟨by rw [hnm_idx]; exact hli, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hnm_idx]; rw [(hs4_frame _ (Or.inl hbi2)).1]; exact hUi
        · simp only [hnm_idx]; rw [(hs4_frame _ (Or.inl hbi3)).1]; exact hVi
        · simp only [hnm_idx]; exact hui
        · simp only [hnm_idx]; exact hvi
        · rw [hnm_i]; exact hbi1
        · rw [hnm_idx]; exact hbi2
        · rw [hnm_idx]; exact hbi3)
      hheapv
    obtain ⟨krec, hkrec, score', pcR, hhR, hheapR, hendR, hpresR, nrR, rrR, hframeR⟩ := hrec
    have hmul : (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * (rem + 1) =
        (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * rem +
          (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) := Nat.mul_succ _ _
    have htot : (arithmeticStep worklistDegreeUpdateCode)^[krec + (2 + (kv + (2 + (ku + 6))))] s =
        (arithmeticStep worklistDegreeUpdateCode)^[krec] s5 := by
      iterate 5 rw [Function.iterate_add_apply]
      rw [run1, run2, run3, run4, run5]
    refine ⟨krec + (2 + (kv + (2 + (ku + 6)))), by omega, score', ?_⟩
    rw [htot]
    have hutt := update_two_targets score target u_e v_e
    refine ⟨pcR, hhR, hheapR, ?_, ?_, ?_, ?_, ?_⟩
    · intro v ⟨i, hi1, hi2, hiv⟩
      rcases eq_or_lt_of_le hi1 with rfl | hi'
      · have hgetD : G.getD idx ⟨0, 0, 0, 0⟩ = G[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
        have hiv' : u_e.val = v.val ∨ v_e.val = v.val := by
          change (G.getD idx ⟨0, 0, 0, 0⟩).u = v.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = v.val at hiv
          rwa [hgetD] at hiv
        rcases hiv' with hu_eq | hv_eq
        · have : v = u_e := Fin.ext hu_eq.symm
          subst v; exact hpresR u_e hutt.1
        · have : v = v_e := Fin.ext hv_eq.symm
          subst v; exact hpresR v_e hutt.2.1
      · apply hendR v
        refine ⟨i, hi', hi2, ?_⟩
        have hnm_i : s5.nm i = s.nm i := (hs4_frame i (Or.inr (by omega))).1
        have h_b : halfEdgeIdxBase + s.nm i < base := (hedge i hi1 hi2).2.2.2.2.2.1
        have hnm_idx : s5.nm (halfEdgeIdxBase + s5.nm i) = s.nm (halfEdgeIdxBase + s.nm i) := by
          rw [hnm_i]; exact (hs4_frame _ (Or.inl h_b)).1
        simpa [hnm_idx] using hiv
    · intro v hv
      exact hpresR v (hutt.2.2 v hv)
    · intro r hr h14 h148 h149
      exact (nrR r hr h14 h148 h149).trans (hs5_nr r hr h14 h148 h149)
    · intro r a b c d' e' f' g'
      exact (rrR r a b c d' e' f' g').trans (hs4_rr r a b c d' e' f' g')
    · intro addr haddr
      have hfr := hframeR addr haddr
      have hfr4 := hs4_frame addr haddr
      exact ⟨hfr.1.trans hfr4.1, hfr.2.trans hfr4.2⟩

private theorem linked_lay1 :
    placedArithBlock lPre1 degreeVertexUpdateCode
      (lMid.map (relocateArithmetic 67) ++ degreeVertexUpdateCode.map (relocateArithmetic 69) ++ lSuf2) =
      linkedDegreeUpdateCode := by
  simp [placedArithBlock, linkedDegreeUpdateCode, lPre1, List.append_assoc]

private theorem linked_lay2 :
    placedArithBlock (lPre1 ++ degreeVertexUpdateCode.map (relocateArithmetic 5) ++
        lMid.map (relocateArithmetic 67))
      degreeVertexUpdateCode lSuf2 = linkedDegreeUpdateCode := by
  have hlen : (lPre1 ++ degreeVertexUpdateCode.map (relocateArithmetic 5) ++
      lMid.map (relocateArithmetic 67)).length = 69 := by
    simp [lPre1, lMid, degreeVertexUpdateCode_length]
  rw [placedArithBlock, hlen]
  simp [linkedDegreeUpdateCode, List.append_assoc]

set_option maxHeartbeats 1500000 in
private theorem linkedDegreeUpdateCode_correct {n : ℕ} (s : ArithmeticState) (G : Graph)
    (d degHBase nextHBase edgeUBase edgeVBase halfEdgeIdxBase links table base : ℕ)
    (xs : List ℕ) (invWeight thresh : ℝ) (degH degG : Fin n → ℝ) (score : Fin n → ℝ)
    (hp : s.pc = 0) (hh : s.halted = false) (hle : n ≤ 2 ^ d)
    (h0 : s.nr 0 = 0) (h103 : s.nr 103 = degHBase) (h105 : s.nr 105 = nextHBase)
    (h108 : s.nr 108 = edgeUBase) (h109 : s.nr 109 = edgeVBase)
    (h110 : s.nr 110 = halfEdgeIdxBase) (h113 : s.nr 113 = 2 ^ d)
    (h114 : s.nr 114 = d) (h118 : s.nr 118 = links) (h120 : s.nr 120 = table)
    (h133 : s.nr 133 = 1) (h136 : s.nr 136 = base) (h144 : s.nr 144 = xs.headD 0)
    (h20 : s.rr 20 = invWeight) (h141 : s.rr 141 = thresh)
    (hnd : xs.Nodup)
    (hsepDeg : ∀ v : Fin n, degHBase + v.val < base)
    (hsepTab : ∀ v : Fin n, table + v.val < base ∧ s.nm (table + v.val) + 1 < base)
    (hcount : ∀ v : Fin n, s.nm (degHBase + v.val) < 2 ^ (d + 1) ∧
      (s.nm (degHBase + v.val) : ℝ) * invWeight = degH v)
    (hdegG : ∀ v : Fin n, s.rm (s.nm (table + v.val) + 1) = degG v)
    (hlinks : ∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2)
    (hsep : links + 2 ^ d * 2 ≤ base)
    (hlist : ∀ x ∈ xs,
      let idx := s.nm (halfEdgeIdxBase + x)
      0 < x ∧ nextHBase + x < base ∧ s.nm (nextHBase + x) = listNext xs x ∧
      ∃ (_ : idx < G.length),
        s.nm (edgeUBase + idx) = G[idx].u ∧
        s.nm (edgeVBase + idx) = G[idx].v ∧
        G[idx].u < n ∧ G[idx].v < n ∧
        halfEdgeIdxBase + x < base ∧
        edgeUBase + idx < base ∧
        edgeVBase + idx < base)
    (hheap : MaxHeapInv n (2 ^ d) base score s.nm s.rm) :
    let target : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
    ∃ k ≤ (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * xs.length + 1,
      ∃ score' : Fin n → ℝ,
      let t := (arithmeticStep linkedDegreeUpdateCode)^[k] s
      t.pc = 134 ∧ t.halted = false ∧
      MaxHeapInv n (2 ^ d) base score' t.nm t.rm ∧
      (∀ v : Fin n, (∃ x ∈ xs,
        let idx := s.nm (halfEdgeIdxBase + x)
        (G.getD idx ⟨0, 0, 0, 0⟩).u = v.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = v.val) →
          score' v = target v) ∧
      (∀ v : Fin n, score v = target v → score' v = target v) ∧
      (∀ r, (r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) → r ≠ 14 → r ≠ 144 → r ≠ 149 → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base ∨ base + 2 * 2 ^ d ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  dsimp only
  induction xs generalizing s score with
  | nil =>
    have hle_sc : s.nr 144 ≤ s.nr 0 := by rw [h144, h0]; decide
    refine ⟨1, by omega, score, ?_⟩
    have f0 : linkedDegreeUpdateCode[0]? = some (.natBranch 144 0 134 1) := rfl
    simp [Function.iterate_one, arithmeticStep, f0, hp, hh, hle_sc]
    exact hheap
  | cons x rest ih =>
    obtain ⟨hx_pos, hnx_b, hnext_x, hidx_lt, hU_s, hV_s, hu_lt, hv_lt, hhi_b, hu_b, hv_b⟩ :=
      hlist x List.mem_cons_self
    rw [listNext_cons, if_pos rfl] at hnext_x
    have hx_gt0 : ¬ x ≤ 0 := by omega
    let idx := s.nm (halfEdgeIdxBase + x)
    let u_e : Fin n := ⟨G[idx].u, hu_lt⟩
    let v_e : Fin n := ⟨G[idx].v, hv_lt⟩
    have f0 : linkedDegreeUpdateCode[0]? = some (.natBranch 144 0 134 1) := rfl
    have f1 : linkedDegreeUpdateCode[1]? = some (.natAdd 149 110 144) := rfl
    have f2 : linkedDegreeUpdateCode[2]? = some (.natLoad 149 149) := rfl
    have f3 : linkedDegreeUpdateCode[3]? = some (.natAdd 21 108 149) := rfl
    have f4 : linkedDegreeUpdateCode[4]? = some (.natLoad 21 21) := rfl
    let s1 := { s with
      pc := 5
      nr := Function.update (Function.update s.nr 149 idx) 21 u_e.val }
    have run1 : (arithmeticStep linkedDegreeUpdateCode)^[5] s = s1 := by
      simp [Function.iterate_succ_apply', arithmeticStep, f0, f1, f2, f3, f4, hp, hh,
        h144, h0, hx_gt0, h110, h108, idx, hU_s, u_e, s1, Function.update_idem]
    let a1 := { s1 with pc := 0 }
    have ha1_nr (r : ℕ) (h21 : r ≠ 21) (h149 : r ≠ 149) : a1.nr r = s.nr r := by
      change s1.nr r = s.nr r
      simp [s1, h21, h149]
    have hdu := degreeVertexUpdateCode_correct a1 d degHBase links table base invWeight thresh
      (degH u_e) (degG u_e) u_e score rfl hh hle
      ((ha1_nr 0 (by decide) (by decide)).trans h0)
      (by simp [a1, s1])
      ((ha1_nr 103 (by decide) (by decide)).trans h103)
      ((ha1_nr 113 (by decide) (by decide)).trans h113)
      ((ha1_nr 114 (by decide) (by decide)).trans h114)
      ((ha1_nr 118 (by decide) (by decide)).trans h118)
      ((ha1_nr 120 (by decide) (by decide)).trans h120)
      ((ha1_nr 133 (by decide) (by decide)).trans h133)
      ((ha1_nr 136 (by decide) (by decide)).trans h136)
      h20 h141 (hcount u_e) (hdegG u_e) hlinks hsep hheap
    obtain ⟨ku, hku, pcu, hhu, hheapu, nru, rru, hframeu⟩ := hdu
    let m2 := (arithmeticStep degreeVertexUpdateCode)^[ku] a1
    have run2 : (arithmeticStep linkedDegreeUpdateCode)^[ku] s1 = arithmeticAt 5 m2 := by
      have hlen1 : lPre1.length = 5 := rfl
      have hst1 : arithmeticAt 5 a1 = s1 := arithmeticAt_eq_of_pc 5 s1 rfl
      have pl := placed_arith_iterate lPre1 degreeVertexUpdateCode
        (lMid.map (relocateArithmetic 67) ++ degreeVertexUpdateCode.map (relocateArithmetic 69) ++ lSuf2)
        ku a1 hhu
      rw [linked_lay1, hlen1, hst1] at pl
      exact pl
    let s2 := arithmeticAt 5 m2
    have hs2_pc : s2.pc = 67 := by change 5 + m2.pc = 67; rw [pcu]
    have hs2_hh : s2.halted = false := hhu
    have hs2_nr (r : ℕ) (hr : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (h14 : r ≠ 14) (h149 : r ≠ 149) :
        s2.nr r = s.nr r := by
      change m2.nr r = s.nr r
      have h21 : r ≠ 21 := by rcases hr with h' | h' <;> omega
      exact (nru r hr h14).trans (ha1_nr r h21 h149)
    have hs2_rr (r : ℕ) (a : r ≠ 60) (b : r ≠ 61) (c : r ≠ 62) (d' : r ≠ 63) (e' : r ≠ 64)
        (f' : r ≠ 80) (g' : r ≠ 81) : s2.rr r = s.rr r := rru r a b c d' e' f' g'
    have hs2_frame (addr : ℕ) (ha : addr < base ∨ base + 2 * 2 ^ d ≤ addr) :
        s2.nm addr = s.nm addr ∧ s2.rm addr = s.rm addr := hframeu addr ha
    have f67 : linkedDegreeUpdateCode[67]? = some (.natAdd 21 109 149) := rfl
    have f68 : linkedDegreeUpdateCode[68]? = some (.natLoad 21 21) := rfl
    have hs2_149 : s2.nr 149 = idx := by
      change m2.nr 149 = idx
      rw [nru 149 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)]
      simp [a1, s1]
    have hs2_109 : s2.nr 109 = edgeVBase := (hs2_nr 109 (Or.inr ⟨by decide, Or.inr (by decide)⟩)
      (by decide) (by decide)).trans h109
    have hs2_V : s2.nm (edgeVBase + idx) = v_e.val := by
      rw [(hs2_frame (edgeVBase + idx) (Or.inl hv_b)).1]
      exact hV_s
    let s3 := { s2 with pc := 69, nr := Function.update s2.nr 21 v_e.val }
    have run3 : (arithmeticStep linkedDegreeUpdateCode)^[2] s2 = s3 := by
      simp [Function.iterate_succ_apply', arithmeticStep, f67, f68, hs2_pc, hs2_hh,
        hs2_109, hs2_149, hs2_V, s3]
    let a3 := { s3 with pc := 0 }
    let target : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
    let scoreU := Function.update score u_e (target u_e)
    have ha3_nr (r : ℕ) (h21 : r ≠ 21) : a3.nr r = s2.nr r := by
      change s3.nr r = s2.nr r
      simp [s3, h21]
    have ha3_nm : a3.nm = s2.nm := rfl
    have ha3_rm : a3.rm = s2.rm := rfl
    have hdv := degreeVertexUpdateCode_correct a3 d degHBase links table base invWeight thresh
      (degH v_e) (degG v_e) v_e scoreU rfl hs2_hh hle
      ((ha3_nr 0 (by decide)).trans ((hs2_nr 0 (Or.inl (by decide)) (by decide) (by decide)).trans h0))
      (by simp [a3, s3])
      ((ha3_nr 103 (by decide)).trans ((hs2_nr 103 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h103))
      ((ha3_nr 113 (by decide)).trans ((hs2_nr 113 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h113))
      ((ha3_nr 114 (by decide)).trans ((hs2_nr 114 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h114))
      ((ha3_nr 118 (by decide)).trans ((hs2_nr 118 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h118))
      ((ha3_nr 120 (by decide)).trans ((hs2_nr 120 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h120))
      ((ha3_nr 133 (by decide)).trans ((hs2_nr 133 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h133))
      ((ha3_nr 136 (by decide)).trans ((hs2_nr 136 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h136))
      ((hs2_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
      ((hs2_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h141)
      ⟨by rw [ha3_nm, (hs2_frame _ (Or.inl (hsepDeg v_e))).1]; exact (hcount v_e).1,
        by rw [ha3_nm, (hs2_frame _ (Or.inl (hsepDeg v_e))).1]; exact (hcount v_e).2⟩
      (by
        rw [ha3_nm, ha3_rm, (hs2_frame (table + v_e.val) (Or.inl (hsepTab v_e).1)).1,
          (hs2_frame (s.nm (table + v_e.val) + 1) (Or.inl (hsepTab v_e).2)).2]
        exact hdegG v_e)
      (fun x hx => by
        rw [ha3_nm, (hs2_frame (links + x) (Or.inl (by omega))).1]
        exact hlinks x hx)
      hsep
      (by rw [ha3_nm, ha3_rm]; exact hheapu)
    obtain ⟨kv, hkv, pcv, hhv, hheapv, nrv, rrv, hframev⟩ := hdv
    let m4 := (arithmeticStep degreeVertexUpdateCode)^[kv] a3
    have run4 : (arithmeticStep linkedDegreeUpdateCode)^[kv] s3 = arithmeticAt 69 m4 := by
      have hlenL : (lPre1 ++ degreeVertexUpdateCode.map (relocateArithmetic 5) ++
          lMid.map (relocateArithmetic 67)).length = 69 := by
        simp [lPre1, lMid, degreeVertexUpdateCode_length]
      have hst3 : arithmeticAt 69 a3 = s3 := arithmeticAt_eq_of_pc 69 s3 rfl
      have pl := placed_arith_iterate
        (lPre1 ++ degreeVertexUpdateCode.map (relocateArithmetic 5) ++ lMid.map (relocateArithmetic 67))
        degreeVertexUpdateCode lSuf2 kv a3 hhv
      rw [linked_lay2, hlenL, hst3] at pl
      exact pl
    let s4 := arithmeticAt 69 m4
    have hs4_pc : s4.pc = 131 := by change 69 + m4.pc = 131; rw [pcv]
    have hs4_hh : s4.halted = false := hhv
    have hs4_nr (r : ℕ) (hr : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (h14 : r ≠ 14) (h149 : r ≠ 149) :
        s4.nr r = s.nr r := by
      change m4.nr r = s.nr r
      have h21 : r ≠ 21 := by rcases hr with h' | h' <;> omega
      exact (nrv r hr h14).trans ((ha3_nr r h21).trans (hs2_nr r hr h14 h149))
    have hs4_rr (r : ℕ) (a : r ≠ 60) (b : r ≠ 61) (c : r ≠ 62) (d' : r ≠ 63) (e' : r ≠ 64)
        (f' : r ≠ 80) (g' : r ≠ 81) : s4.rr r = s.rr r :=
      (rrv r a b c d' e' f' g').trans (hs2_rr r a b c d' e' f' g')
    have hs4_frame (addr : ℕ) (ha : addr < base ∨ base + 2 * 2 ^ d ≤ addr) :
        s4.nm addr = s.nm addr ∧ s4.rm addr = s.rm addr := by
      have hf4 := hframev addr ha
      have hf2 := hs2_frame addr ha
      change m4.nm addr = a3.nm addr ∧ m4.rm addr = a3.rm addr at hf4
      dsimp only [s4, arithmeticAt]
      rw [hf4.1, hf4.2, ha3_nm, ha3_rm]
      exact hf2
    have f131 : linkedDegreeUpdateCode[131]? = some (.natAdd 149 105 144) := rfl
    have f132 : linkedDegreeUpdateCode[132]? = some (.natLoad 144 149) := rfl
    have f133 : linkedDegreeUpdateCode[133]? = some (.jump 0) := rfl
    have hs4_105 : s4.nr 105 = nextHBase := (hs4_nr 105 (Or.inr ⟨by decide, Or.inr (by decide)⟩)
      (by decide) (by decide)).trans h105
    have hs4_144 : s4.nr 144 = x := by
      have := (hs4_nr 144 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide)).trans h144
      simpa using this
    have hs4_next : s4.nm (nextHBase + x) = rest.headD 0 := by
      rw [(hs4_frame _ (Or.inl hnx_b)).1]
      exact hnext_x
    let s5 := { s4 with
      pc := 0
      nr := Function.update (Function.update s4.nr 149 (nextHBase + x)) 144 (rest.headD 0) }
    have run5 : (arithmeticStep linkedDegreeUpdateCode)^[3] s4 = s5 := by
      simp [Function.iterate_succ_apply', arithmeticStep, f131, f132, f133, hs4_pc, hs4_hh,
        hs4_105, hs4_144, hs4_next, s5]
    have hs5_nr (r : ℕ) (hr : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (h14 : r ≠ 14)
        (h144 : r ≠ 144) (h149 : r ≠ 149) : s5.nr r = s.nr r := by
      change (Function.update (Function.update s4.nr 149 (nextHBase + x)) 144 (rest.headD 0)) r = s.nr r
      rw [Function.update_of_ne h144, Function.update_of_ne h149]
      exact hs4_nr r hr h14 h149
    let scoreUV := Function.update scoreU v_e (target v_e)
    have hrec := ih s5 scoreUV rfl hs4_hh
      ((hs5_nr 0 (Or.inl (by decide)) (by decide) (by decide) (by decide)).trans h0)
      ((hs5_nr 103 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h103)
      ((hs5_nr 105 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h105)
      ((hs5_nr 108 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h108)
      ((hs5_nr 109 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h109)
      ((hs5_nr 110 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h110)
      ((hs5_nr 113 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h113)
      ((hs5_nr 114 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h114)
      ((hs5_nr 118 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h118)
      ((hs5_nr 120 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h120)
      ((hs5_nr 133 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h133)
      ((hs5_nr 136 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h136)
      (by simp [s5])
      ((hs4_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
      ((hs4_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h141)
      (List.nodup_cons.mp hnd).2
      (fun v => ⟨(hsepTab v).1, by rw [(hs4_frame _ (Or.inl (hsepTab v).1)).1]; exact (hsepTab v).2⟩)
      (fun v => ⟨by rw [(hs4_frame _ (Or.inl (hsepDeg v))).1]; exact (hcount v).1,
        by rw [(hs4_frame _ (Or.inl (hsepDeg v))).1]; exact (hcount v).2⟩)
      (fun v => by
        rw [(hs4_frame (table + v.val) (Or.inl (hsepTab v).1)).1,
          (hs4_frame (s.nm (table + v.val) + 1) (Or.inl (hsepTab v).2)).2]
        exact hdegG v)
      (fun x' hx' => by
        rw [(hs4_frame (links + x') (Or.inl (by omega))).1]
        exact hlinks x' hx')
      (fun y hy => by
        have hy_mem : y ∈ x :: rest := List.mem_cons_of_mem _ hy
        obtain ⟨hy_pos, hny_b, hny_next, hy_lt, hy_U, hy_V, hy_u, hy_v, hy_bi1, hy_bi2, hy_bi3⟩ :=
          hlist y hy_mem
        have hne_xy : x ≠ y := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hy)
        have hnm_idx : s5.nm (halfEdgeIdxBase + y) = s.nm (halfEdgeIdxBase + y) :=
          (hs4_frame _ (Or.inl hy_bi1)).1
        refine ⟨hy_pos, hny_b, ?_, by rw [hnm_idx]; exact hy_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have := (hs4_frame _ (Or.inl hny_b)).1
          change s5.nm (nextHBase + y) = listNext rest y
          rw [this, hny_next, listNext_cons, if_neg hne_xy]
        · simp only [hnm_idx]; rw [(hs4_frame _ (Or.inl hy_bi2)).1]; exact hy_U
        · simp only [hnm_idx]; rw [(hs4_frame _ (Or.inl hy_bi3)).1]; exact hy_V
        · simp only [hnm_idx]; exact hy_u
        · simp only [hnm_idx]; exact hy_v
        · exact hy_bi1
        · rw [hnm_idx]; exact hy_bi2
        · rw [hnm_idx]; exact hy_bi3)
      hheapv
    obtain ⟨krec, hkrec, score', pcR, hhR, hheapR, hendR, hpresR, nrR, rrR, hframeR⟩ := hrec
    have hmul : (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * (rest.length + 1) =
        (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * rest.length +
          (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) := Nat.mul_succ _ _
    have htot : (arithmeticStep linkedDegreeUpdateCode)^[krec + (3 + (kv + (2 + (ku + 5))))] s =
        (arithmeticStep linkedDegreeUpdateCode)^[krec] s5 := by
      iterate 5 rw [Function.iterate_add_apply]
      rw [run1, run2, run3, run4, run5]
    refine ⟨krec + (3 + (kv + (2 + (ku + 5)))), by simp only [List.length_cons]; omega, score', ?_⟩
    rw [htot]
    have hutt := update_two_targets score target u_e v_e
    refine ⟨pcR, hhR, hheapR, ?_, ?_, ?_, ?_, ?_⟩
    · intro v ⟨y, hy, hyv⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · have hgetD : G.getD idx ⟨0, 0, 0, 0⟩ = G[idx] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]; rfl
        have hyv' : u_e.val = v.val ∨ v_e.val = v.val := by
          change (G.getD idx ⟨0, 0, 0, 0⟩).u = v.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = v.val at hyv
          rwa [hgetD] at hyv
        rcases hyv' with hu_eq | hv_eq
        · have : v = u_e := Fin.ext hu_eq.symm
          subst v; exact hpresR u_e hutt.1
        · have : v = v_e := Fin.ext hv_eq.symm
          subst v; exact hpresR v_e hutt.2.1
      · apply hendR v
        refine ⟨y, hy', ?_⟩
        have hy_bi1 : halfEdgeIdxBase + y < base := (hlist y hy).2.2.2.2.2.2.2.2.1
        have hnm_idx : s5.nm (halfEdgeIdxBase + y) = s.nm (halfEdgeIdxBase + y) :=
          (hs4_frame _ (Or.inl hy_bi1)).1
        simpa [hnm_idx] using hyv
    · intro v hv
      exact hpresR v (hutt.2.2 v hv)
    · intro r hr h14 h144 h149
      exact (nrR r hr h14 h144 h149).trans (hs5_nr r hr h14 h144 h149)
    · intro r a b c d' e' f' g'
      exact (rrR r a b c d' e' f' g').trans (hs4_rr r a b c d' e' f' g')
    · intro addr haddr
      have hfr := hframeR addr haddr
      have hfr4 := hs4_frame addr haddr
      exact ⟨hfr.1.trans hfr4.1, hfr.2.trans hfr4.2⟩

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

private theorem rpo_lay1 :
    placedArithBlock rpoPre degreeVertexUpdateCode
      (rpoMid1.map (relocateArithmetic 63) ++
        worklistDegreeUpdateCode.map (relocateArithmetic 64) ++
        rpoMid2.map (relocateArithmetic 198) ++
        linkedDegreeUpdateCode.map (relocateArithmetic 200)) = refreshPostCode := by
  simp [placedArithBlock, refreshPostCode, rpoPre, List.append_assoc]

private theorem rpo_lay2 :
    placedArithBlock
      (rpoPre ++ degreeVertexUpdateCode.map (relocateArithmetic 1) ++
        rpoMid1.map (relocateArithmetic 63))
      worklistDegreeUpdateCode
      (rpoMid2.map (relocateArithmetic 198) ++
        linkedDegreeUpdateCode.map (relocateArithmetic 200)) = refreshPostCode := by
  have hlen : (rpoPre ++ degreeVertexUpdateCode.map (relocateArithmetic 1) ++
      rpoMid1.map (relocateArithmetic 63)).length = 64 := by
    simp [rpoPre, rpoMid1, degreeVertexUpdateCode_length]
  rw [placedArithBlock, hlen]
  simp [refreshPostCode, List.append_assoc]

private theorem rpo_lay3 :
    placedArithBlock
      (rpoPre ++ degreeVertexUpdateCode.map (relocateArithmetic 1) ++
        rpoMid1.map (relocateArithmetic 63) ++
        worklistDegreeUpdateCode.map (relocateArithmetic 64) ++
        rpoMid2.map (relocateArithmetic 198))
      linkedDegreeUpdateCode [] = refreshPostCode := by
  have hlen : (rpoPre ++ degreeVertexUpdateCode.map (relocateArithmetic 1) ++
      rpoMid1.map (relocateArithmetic 63) ++
      worklistDegreeUpdateCode.map (relocateArithmetic 64) ++
      rpoMid2.map (relocateArithmetic 198)).length = 200 := by
    simp [rpoPre, rpoMid1, rpoMid2, degreeVertexUpdateCode_length, worklistDegreeUpdateCode_length]
  rw [placedArithBlock, hlen]
  simp [refreshPostCode, List.append_assoc]

set_option maxHeartbeats 2500000 in
private theorem refreshPostCode_correct {n : ℕ} (s : ArithmeticState) (G : Graph)
    (d degHBase headHBase nextHBase edgeUBase edgeVBase halfEdgeIdxBase links table base
      worklistBase rem : ℕ)
    (u : Fin n) (xs_new : List ℕ) (invWeight thresh : ℝ) (degH degG : Fin n → ℝ) (score : Fin n → ℝ)
    (hp : s.pc = 0) (hh : s.halted = false) (hle : n ≤ 2 ^ d)
    (h0 : s.nr 0 = 0) (h10 : s.nr 10 = u.val) (h103 : s.nr 103 = degHBase)
    (h104 : s.nr 104 = headHBase) (h105 : s.nr 105 = nextHBase)
    (h108 : s.nr 108 = edgeUBase) (h109 : s.nr 109 = edgeVBase)
    (h110 : s.nr 110 = halfEdgeIdxBase) (h113 : s.nr 113 = 2 ^ d)
    (h114 : s.nr 114 = d) (h118 : s.nr 118 = links) (h120 : s.nr 120 = table)
    (h133 : s.nr 133 = 1) (h136 : s.nr 136 = base) (h137 : s.nr 137 = worklistBase)
    (h147 : s.nr 147 = worklistBase + rem)
    (h20 : s.rr 20 = invWeight) (h141 : s.rr 141 = thresh)
    (hsepDeg : ∀ v : Fin n, degHBase + v.val < base)
    (hsepTab : ∀ v : Fin n, table + v.val < base ∧ s.nm (table + v.val) + 1 < base)
    (hcount : ∀ v : Fin n, s.nm (degHBase + v.val) < 2 ^ (d + 1) ∧
      (s.nm (degHBase + v.val) : ℝ) * invWeight = degH v)
    (hdegG : ∀ v : Fin n, s.rm (s.nm (table + v.val) + 1) = degG v)
    (hlinks : ∀ x < 2 ^ d * 2, s.nm (links + x) = x / 2)
    (hsep : links + 2 ^ d * 2 ≤ base)
    (hwork_low : base + 2 * 2 ^ d ≤ worklistBase)
    (hedge_old : ∀ i, worklistBase ≤ i → i < worklistBase + rem →
      let h := s.nm i
      let idx := s.nm (halfEdgeIdxBase + h)
      ∃ (_ : idx < G.length),
        s.nm (edgeUBase + idx) = G[idx].u ∧
        s.nm (edgeVBase + idx) = G[idx].v ∧
        G[idx].u < n ∧ G[idx].v < n ∧
        halfEdgeIdxBase + h < base ∧
        edgeUBase + idx < base ∧
        edgeVBase + idx < base)
    (hhead_new : s.nm (headHBase + u.val) = xs_new.headD 0)
    (hhead_b : headHBase + u.val < base)
    (hnd_new : xs_new.Nodup)
    (hlist_new : ∀ x ∈ xs_new,
      let idx := s.nm (halfEdgeIdxBase + x)
      0 < x ∧ nextHBase + x < base ∧ s.nm (nextHBase + x) = listNext xs_new x ∧
      ∃ (_ : idx < G.length),
        s.nm (edgeUBase + idx) = G[idx].u ∧
        s.nm (edgeVBase + idx) = G[idx].v ∧
        G[idx].u < n ∧ G[idx].v < n ∧
        halfEdgeIdxBase + x < base ∧
        edgeUBase + idx < base ∧
        edgeVBase + idx < base)
    (hheap : MaxHeapInv n (2 ^ d) base score s.nm s.rm)
    (hcover : ∀ w : Fin n,
      score w = (if thresh < |degH w - degG w| then (1 : ℝ) else 0) ∨
      w = u ∨
      (∃ i, worklistBase ≤ i ∧ i < worklistBase + rem ∧
        let idx := s.nm (halfEdgeIdxBase + s.nm i)
        (G.getD idx ⟨0, 0, 0, 0⟩).u = w.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = w.val) ∨
      (∃ x ∈ xs_new,
        let idx := s.nm (halfEdgeIdxBase + x)
        (G.getD idx ⟨0, 0, 0, 0⟩).u = w.val ∨ (G.getD idx ⟨0, 0, 0, 0⟩).v = w.val)) :
    let target : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
    let stepDeg := (d + 1) * (5 * d + 10) + 15 * (d + 1) + 32
    ∃ k ≤ stepDeg + (2 * stepDeg + 10) * (rem + xs_new.length) + 6,
      let t := (arithmeticStep refreshPostCode)^[k] s
      t.pc = 334 ∧ t.halted = false ∧
      MaxHeapInv n (2 ^ d) base target t.nm t.rm ∧
      (∀ r, (r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) →
        r ≠ 14 → r ≠ 144 → r ≠ 148 → r ≠ 149 → t.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → r ≠ 62 → r ≠ 63 → r ≠ 64 → r ≠ 80 → r ≠ 81 → t.rr r = s.rr r) ∧
      (∀ addr, addr < base ∨ base + 2 * 2 ^ d ≤ addr → t.nm addr = s.nm addr ∧ t.rm addr = s.rm addr) := by
  dsimp only
  let target : Fin n → ℝ := fun v => if thresh < |degH v - degG v| then 1 else 0
  let s1 := { s with pc := 1, nr := Function.update s.nr 21 u.val }
  have run1 : (arithmeticStep refreshPostCode)^[1] s = s1 := by
    have f0 : refreshPostCode[0]? = some (.natAdd 21 10 0) := rfl
    simp [Function.iterate_one, arithmeticStep, f0, hp, hh, h10, h0, s1]
  let a1 := { s1 with pc := 0 }
  have ha1_nr (r : ℕ) (h21 : r ≠ 21) : a1.nr r = s.nr r := by
    change s1.nr r = s.nr r
    simp [s1, h21]
  have hd1 := degreeVertexUpdateCode_correct a1 d degHBase links table base invWeight thresh
    (degH u) (degG u) u score rfl hh hle
    ((ha1_nr 0 (by decide)).trans h0)
    (by simp [a1, s1])
    ((ha1_nr 103 (by decide)).trans h103)
    ((ha1_nr 113 (by decide)).trans h113)
    ((ha1_nr 114 (by decide)).trans h114)
    ((ha1_nr 118 (by decide)).trans h118)
    ((ha1_nr 120 (by decide)).trans h120)
    ((ha1_nr 133 (by decide)).trans h133)
    ((ha1_nr 136 (by decide)).trans h136)
    h20 h141 (hcount u) (hdegG u) hlinks hsep hheap
  obtain ⟨k1, hk1, pc1, hh1, hheap1, nr1, rr1, hframe1⟩ := hd1
  let m2 := (arithmeticStep degreeVertexUpdateCode)^[k1] a1
  have run2 : (arithmeticStep refreshPostCode)^[k1] s1 = arithmeticAt 1 m2 := by
    have hlen1 : rpoPre.length = 1 := rfl
    have hst1 : arithmeticAt 1 a1 = s1 := arithmeticAt_eq_of_pc' 1 s1 rfl
    have pl := placed_arith_iterate rpoPre degreeVertexUpdateCode
      (rpoMid1.map (relocateArithmetic 63) ++ worklistDegreeUpdateCode.map (relocateArithmetic 64) ++
        rpoMid2.map (relocateArithmetic 198) ++ linkedDegreeUpdateCode.map (relocateArithmetic 200))
      k1 a1 hh1
    rw [rpo_lay1, hlen1, hst1] at pl
    exact pl
  let s2 := arithmeticAt 1 m2
  have hs2_pc : s2.pc = 63 := by change 1 + m2.pc = 63; rw [pc1]
  have hs2_hh : s2.halted = false := hh1
  have hs2_nr (r : ℕ) (hr : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (h14 : r ≠ 14) :
      s2.nr r = s.nr r := by
    change m2.nr r = s.nr r
    have h21 : r ≠ 21 := by rcases hr with h' | h' <;> omega
    exact (nr1 r hr h14).trans (ha1_nr r h21)
  have hs2_rr (r : ℕ) (a : r ≠ 60) (b : r ≠ 61) (c : r ≠ 62) (d' : r ≠ 63) (e' : r ≠ 64)
      (f' : r ≠ 80) (g' : r ≠ 81) : s2.rr r = s.rr r := rr1 r a b c d' e' f' g'
  have hs2_frame (addr : ℕ) (ha : addr < base ∨ base + 2 * 2 ^ d ≤ addr) :
      s2.nm addr = s.nm addr ∧ s2.rm addr = s.rm addr := hframe1 addr ha
  have f63 : refreshPostCode[63]? = some (.natAdd 148 137 0) := rfl
  let s3 := { s2 with pc := 64, nr := Function.update s2.nr 148 worklistBase }
  have run3 : (arithmeticStep refreshPostCode)^[1] s2 = s3 := by
    have e137 : s2.nr 137 = worklistBase := (hs2_nr 137 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h137
    have e0 : s2.nr 0 = 0 := (hs2_nr 0 (Or.inl (by decide)) (by decide)).trans h0
    simp [Function.iterate_one, arithmeticStep, f63, hs2_pc, hs2_hh, e137, e0, s3]
  let a3 := { s3 with pc := 0 }
  have ha3_nr (r : ℕ) (h148 : r ≠ 148) : a3.nr r = s2.nr r := by
    change s3.nr r = s2.nr r
    simp [s3, h148]
  have ha3_nm : a3.nm = s2.nm := rfl
  have ha3_rm : a3.rm = s2.rm := rfl
  let score1 := Function.update score u (target u)
  have hwork := worklistDegreeUpdateCode_correct a3 G d degHBase edgeUBase edgeVBase halfEdgeIdxBase
    links table base worklistBase (worklistBase + rem) rem invWeight thresh degH degG score1
    rfl rfl hs2_hh hle
    ((ha3_nr 0 (by decide)).trans ((hs2_nr 0 (Or.inl (by decide)) (by decide)).trans h0))
    ((ha3_nr 103 (by decide)).trans ((hs2_nr 103 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h103))
    ((ha3_nr 108 (by decide)).trans ((hs2_nr 108 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h108))
    ((ha3_nr 109 (by decide)).trans ((hs2_nr 109 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h109))
    ((ha3_nr 110 (by decide)).trans ((hs2_nr 110 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h110))
    ((ha3_nr 113 (by decide)).trans ((hs2_nr 113 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h113))
    ((ha3_nr 114 (by decide)).trans ((hs2_nr 114 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h114))
    ((ha3_nr 118 (by decide)).trans ((hs2_nr 118 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h118))
    ((ha3_nr 120 (by decide)).trans ((hs2_nr 120 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h120))
    ((ha3_nr 133 (by decide)).trans ((hs2_nr 133 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h133))
    ((ha3_nr 136 (by decide)).trans ((hs2_nr 136 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h136))
    ((ha3_nr 147 (by decide)).trans ((hs2_nr 147 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide)).trans h147))
    (by simp [a3, s3])
    ((hs2_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
    ((hs2_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h141)
    hsepDeg
    (fun v => ⟨(hsepTab v).1, by rw [ha3_nm, (hs2_frame _ (Or.inl (hsepTab v).1)).1]; exact (hsepTab v).2⟩)
    (fun v => ⟨by rw [ha3_nm, (hs2_frame _ (Or.inl (hsepDeg v))).1]; exact (hcount v).1,
      by rw [ha3_nm, (hs2_frame _ (Or.inl (hsepDeg v))).1]; exact (hcount v).2⟩)
    (fun v => by
      rw [ha3_nm, ha3_rm, (hs2_frame _ (Or.inl (hsepTab v).1)).1,
        (hs2_frame _ (Or.inl (hsepTab v).2)).2]
      exact hdegG v)
    (fun x hx => by rw [ha3_nm, (hs2_frame _ (Or.inl (by omega))).1]; exact hlinks x hx)
    hsep hwork_low
    (fun i hi1 hi2 => by
      have hnm_i : a3.nm i = s.nm i := (hs2_frame i (Or.inr (by omega))).1
      have h_b : halfEdgeIdxBase + s.nm i < base := (hedge_old i hi1 hi2).2.2.2.2.2.1
      have hnm_idx : a3.nm (halfEdgeIdxBase + a3.nm i) = s.nm (halfEdgeIdxBase + s.nm i) := by
        rw [ha3_nm, hnm_i]; exact (hs2_frame _ (Or.inl h_b)).1
      obtain ⟨hli, hUi, hVi, hui, hvi, hbi1, hbi2, hbi3⟩ := hedge_old i hi1 hi2
      have hGeq : ∀ (k : ℕ) (hk : k < G.length), k = s.nm (halfEdgeIdxBase + s.nm i) →
          G[k]'hk = G[s.nm (halfEdgeIdxBase + s.nm i)]'hli := by
        rintro k hk rfl; rfl
      have hG_i := hGeq _ (by rw [hnm_idx]; exact hli) hnm_idx
      have heqU : a3.nm (edgeUBase + a3.nm (halfEdgeIdxBase + a3.nm i)) =
          s.nm (edgeUBase + s.nm (halfEdgeIdxBase + s.nm i)) := by
        rw [hnm_idx, ha3_nm, (hs2_frame _ (Or.inl hbi2)).1]
      have heqV : a3.nm (edgeVBase + a3.nm (halfEdgeIdxBase + a3.nm i)) =
          s.nm (edgeVBase + s.nm (halfEdgeIdxBase + s.nm i)) := by
        rw [hnm_idx, ha3_nm, (hs2_frame _ (Or.inl hbi3)).1]
      refine ⟨by rw [hnm_idx]; exact hli, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [heqU, hG_i]; exact hUi
      · rw [heqV, hG_i]; exact hVi
      · rw [hG_i]; exact hui
      · rw [hG_i]; exact hvi
      · rw [ha3_nm, hnm_i]; exact hbi1
      · rw [hnm_idx]; exact hbi2
      · rw [hnm_idx]; exact hbi3)
    (by rw [ha3_nm, ha3_rm]; exact hheap1)
  obtain ⟨k2, hk2, score2, pc2, hh2, hheap2, hend2, hpres2, nr2, rr2, hframe2⟩ := hwork
  let m4 := (arithmeticStep worklistDegreeUpdateCode)^[k2] a3
  have run4 : (arithmeticStep refreshPostCode)^[k2] s3 = arithmeticAt 64 m4 := by
    have hlenL : (rpoPre ++ degreeVertexUpdateCode.map (relocateArithmetic 1) ++
        rpoMid1.map (relocateArithmetic 63)).length = 64 := by
      simp [rpoPre, rpoMid1, degreeVertexUpdateCode_length]
    have hst3 : arithmeticAt 64 a3 = s3 := arithmeticAt_eq_of_pc' 64 s3 rfl
    have pl := placed_arith_iterate
      (rpoPre ++ degreeVertexUpdateCode.map (relocateArithmetic 1) ++ rpoMid1.map (relocateArithmetic 63))
      worklistDegreeUpdateCode
      (rpoMid2.map (relocateArithmetic 198) ++ linkedDegreeUpdateCode.map (relocateArithmetic 200))
      k2 a3 hh2
    rw [rpo_lay2, hlenL, hst3] at pl
    exact pl
  let s4 := arithmeticAt 64 m4
  have hs4_pc : s4.pc = 198 := by change 64 + m4.pc = 198; rw [pc2]
  have hs4_hh : s4.halted = false := hh2
  have hs4_nr (r : ℕ) (hr : r < 13 ∨ (23 ≤ r ∧ (r < 80 ∨ 89 < r))) (h14 : r ≠ 14)
      (h148 : r ≠ 148) (h149 : r ≠ 149) : s4.nr r = s.nr r := by
    change m4.nr r = s.nr r
    exact (nr2 r hr h14 h148 h149).trans ((ha3_nr r h148).trans (hs2_nr r hr h14))
  have hs4_rr (r : ℕ) (a : r ≠ 60) (b : r ≠ 61) (c : r ≠ 62) (d' : r ≠ 63) (e' : r ≠ 64)
      (f' : r ≠ 80) (g' : r ≠ 81) : s4.rr r = s.rr r :=
    (rr2 r a b c d' e' f' g').trans (hs2_rr r a b c d' e' f' g')
  have hs4_frame (addr : ℕ) (ha : addr < base ∨ base + 2 * 2 ^ d ≤ addr) :
      s4.nm addr = s.nm addr ∧ s4.rm addr = s.rm addr := by
    have hf4 := hframe2 addr ha
    have hf2 := hs2_frame addr ha
    change m4.nm addr = a3.nm addr ∧ m4.rm addr = a3.rm addr at hf4
    dsimp only [s4, arithmeticAt]
    rw [hf4.1, hf4.2, ha3_nm, ha3_rm]
    exact hf2
  have f198 : refreshPostCode[198]? = some (.natAdd 144 104 10) := rfl
  have f199 : refreshPostCode[199]? = some (.natLoad 144 144) := rfl
  let s5 := { s4 with pc := 200, nr := Function.update s4.nr 144 (xs_new.headD 0) }
  have run5 : (arithmeticStep refreshPostCode)^[2] s4 = s5 := by
    have e104 : s4.nr 104 = headHBase := (hs4_nr 104 (Or.inr ⟨by decide, Or.inr (by decide)⟩)
      (by decide) (by decide) (by decide)).trans h104
    have e10 : s4.nr 10 = u.val := (hs4_nr 10 (Or.inl (by decide))
      (by decide) (by decide) (by decide)).trans h10
    have ehd : s4.nm (headHBase + u.val) = xs_new.headD 0 := by
      rw [(hs4_frame _ (Or.inl hhead_b)).1]; exact hhead_new
    simp [Function.iterate_succ_apply', arithmeticStep, f198, f199, hs4_pc, hs4_hh,
      e104, e10, ehd, s5, Function.update_idem]
  let a5 := { s5 with pc := 0 }
  have ha5_nr (r : ℕ) (h144 : r ≠ 144) : a5.nr r = s4.nr r := by
    change s5.nr r = s4.nr r
    simp [s5, h144]
  have ha5_nm : a5.nm = s4.nm := rfl
  have ha5_rm : a5.rm = s4.rm := rfl
  have hlink := linkedDegreeUpdateCode_correct a5 G d degHBase nextHBase edgeUBase edgeVBase
    halfEdgeIdxBase links table base xs_new invWeight thresh degH degG score2 rfl hs4_hh hle
    ((ha5_nr 0 (by decide)).trans ((hs4_nr 0 (Or.inl (by decide)) (by decide) (by decide) (by decide)).trans h0))
    ((ha5_nr 103 (by decide)).trans ((hs4_nr 103 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h103))
    ((ha5_nr 105 (by decide)).trans ((hs4_nr 105 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h105))
    ((ha5_nr 108 (by decide)).trans ((hs4_nr 108 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h108))
    ((ha5_nr 109 (by decide)).trans ((hs4_nr 109 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h109))
    ((ha5_nr 110 (by decide)).trans ((hs4_nr 110 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h110))
    ((ha5_nr 113 (by decide)).trans ((hs4_nr 113 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h113))
    ((ha5_nr 114 (by decide)).trans ((hs4_nr 114 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h114))
    ((ha5_nr 118 (by decide)).trans ((hs4_nr 118 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h118))
    ((ha5_nr 120 (by decide)).trans ((hs4_nr 120 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h120))
    ((ha5_nr 133 (by decide)).trans ((hs4_nr 133 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h133))
    ((ha5_nr 136 (by decide)).trans ((hs4_nr 136 (Or.inr ⟨by decide, Or.inr (by decide)⟩) (by decide) (by decide) (by decide)).trans h136))
    (by simp [a5, s5])
    ((hs4_rr 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
    ((hs4_rr 141 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h141)
    hnd_new hsepDeg
    (fun v => ⟨(hsepTab v).1, by rw [ha5_nm, (hs4_frame _ (Or.inl (hsepTab v).1)).1]; exact (hsepTab v).2⟩)
    (fun v => ⟨by rw [ha5_nm, (hs4_frame _ (Or.inl (hsepDeg v))).1]; exact (hcount v).1,
      by rw [ha5_nm, (hs4_frame _ (Or.inl (hsepDeg v))).1]; exact (hcount v).2⟩)
    (fun v => by
      rw [ha5_nm, ha5_rm, (hs4_frame _ (Or.inl (hsepTab v).1)).1,
        (hs4_frame _ (Or.inl (hsepTab v).2)).2]
      exact hdegG v)
    (fun x hx => by rw [ha5_nm, (hs4_frame _ (Or.inl (by omega))).1]; exact hlinks x hx)
    hsep
    (fun x hx => by
      obtain ⟨hx_pos, hnx_b, hx_next, hx_lt, hx_U, hx_V, hx_u, hx_v, hx_bi1, hx_bi2, hx_bi3⟩ :=
        hlist_new x hx
      have hnm_idx : a5.nm (halfEdgeIdxBase + x) = s.nm (halfEdgeIdxBase + x) := by
        rw [ha5_nm]; exact (hs4_frame _ (Or.inl hx_bi1)).1
      have hGeq : ∀ (k : ℕ) (hk : k < G.length), k = s.nm (halfEdgeIdxBase + x) →
          G[k]'hk = G[s.nm (halfEdgeIdxBase + x)]'hx_lt := by
        rintro k hk rfl; rfl
      have hG_x := hGeq _ (by rw [hnm_idx]; exact hx_lt) hnm_idx
      have heqU : a5.nm (edgeUBase + a5.nm (halfEdgeIdxBase + x)) =
          s.nm (edgeUBase + s.nm (halfEdgeIdxBase + x)) := by
        rw [hnm_idx, ha5_nm, (hs4_frame _ (Or.inl hx_bi2)).1]
      have heqV : a5.nm (edgeVBase + a5.nm (halfEdgeIdxBase + x)) =
          s.nm (edgeVBase + s.nm (halfEdgeIdxBase + x)) := by
        rw [hnm_idx, ha5_nm, (hs4_frame _ (Or.inl hx_bi3)).1]
      refine ⟨hx_pos, hnx_b, ?_, by rw [hnm_idx]; exact hx_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ha5_nm, (hs4_frame _ (Or.inl hnx_b)).1]; exact hx_next
      · rw [heqU, hG_x]; exact hx_U
      · rw [heqV, hG_x]; exact hx_V
      · rw [hG_x]; exact hx_u
      · rw [hG_x]; exact hx_v
      · exact hx_bi1
      · rw [hnm_idx]; exact hx_bi2
      · rw [hnm_idx]; exact hx_bi3)
    hheap2
  obtain ⟨k3, hk3, score3, pc3, hh3, hheap3, hend3, hpres3, nr3, rr3, hframe3⟩ := hlink
  let m6 := (arithmeticStep linkedDegreeUpdateCode)^[k3] a5
  have run6 : (arithmeticStep refreshPostCode)^[k3] s5 = arithmeticAt 200 m6 := by
    have hlenL : (rpoPre ++ degreeVertexUpdateCode.map (relocateArithmetic 1) ++
        rpoMid1.map (relocateArithmetic 63) ++
        worklistDegreeUpdateCode.map (relocateArithmetic 64) ++
        rpoMid2.map (relocateArithmetic 198)).length = 200 := by
      simp [rpoPre, rpoMid1, rpoMid2, degreeVertexUpdateCode_length, worklistDegreeUpdateCode_length]
    have hst5 : arithmeticAt 200 a5 = s5 := arithmeticAt_eq_of_pc' 200 s5 rfl
    have pl := placed_arith_iterate
      (rpoPre ++ degreeVertexUpdateCode.map (relocateArithmetic 1) ++
        rpoMid1.map (relocateArithmetic 63) ++
        worklistDegreeUpdateCode.map (relocateArithmetic 64) ++
        rpoMid2.map (relocateArithmetic 198))
      linkedDegreeUpdateCode [] k3 a5 hh3
    rw [rpo_lay3, hlenL, hst5] at pl
    exact pl
  have hscore_eq : score3 = target := by
    funext w
    rcases hcover w with hok | rfl | ⟨i, hi1, hi2, hiv⟩ | ⟨x, hx, hxv⟩
    · have hs1_w : score1 w = target w := by
        by_cases hwu : w = u
        · subst hwu; simp [score1]
        · simp [score1, hwu, hok, target]
      exact hpres3 w (hpres2 w hs1_w)
    · exact hpres3 w (hpres2 w (by simp [score1, target]))
    · have hw2 : score2 w = target w := by
        apply hend2 w
        refine ⟨i, hi1, hi2, ?_⟩
        have hnm_i : a3.nm i = s.nm i := (hs2_frame i (Or.inr (by omega))).1
        have h_b : halfEdgeIdxBase + s.nm i < base := (hedge_old i hi1 hi2).2.2.2.2.2.1
        have hnm_idx : a3.nm (halfEdgeIdxBase + a3.nm i) = s.nm (halfEdgeIdxBase + s.nm i) := by
          rw [ha3_nm, hnm_i]; exact (hs2_frame _ (Or.inl h_b)).1
        simpa [hnm_idx] using hiv
      exact hpres3 w hw2
    · apply hend3 w
      refine ⟨x, hx, ?_⟩
      have hx_bi1 : halfEdgeIdxBase + x < base := (hlist_new x hx).2.2.2.2.2.2.2.2.1
      have hnm_idx : a5.nm (halfEdgeIdxBase + x) = s.nm (halfEdgeIdxBase + x) := by
        rw [ha5_nm]; exact (hs4_frame _ (Or.inl hx_bi1)).1
      simpa [hnm_idx] using hxv
  have hmul : (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * (rem + xs_new.length) =
      (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * rem +
        (2 * ((d + 1) * (5 * d + 10) + 15 * (d + 1) + 32) + 10) * xs_new.length := Nat.mul_add _ _ _
  refine ⟨k3 + (2 + (k2 + (1 + (k1 + 1)))), by omega, ?_⟩
  have hcomp : (arithmeticStep refreshPostCode)^[k3 + (2 + (k2 + (1 + (k1 + 1))))] s =
      arithmeticAt 200 m6 := by
    simp only [Function.iterate_add_apply]
    rw [run1, run2, run3, run4, run5, run6]
  rw [hcomp]
  refine ⟨by change 200 + m6.pc = 334; rw [pc3], hh3, ?_, ?_, ?_, ?_⟩
  · dsimp only [arithmeticAt]; rw [hscore_eq] at hheap3; exact hheap3
  · intro r hr h14 h144 h148 h149
    exact (nr3 r hr h14 h144 h149).trans ((ha5_nr r h144).trans (hs4_nr r hr h14 h148 h149))
  · intro r a b c d' e' f' g'
    exact (rr3 r a b c d' e' f' g').trans (hs4_rr r a b c d' e' f' g')
  · intro addr haddr
    have hf6 := hframe3 addr haddr
    have hf4 := hs4_frame addr haddr
    change m6.nm addr = a5.nm addr ∧ m6.rm addr = a5.rm addr at hf6
    dsimp only [arithmeticAt]
    rw [hf6.1, hf6.2, ha5_nm, ha5_rm]
    exact hf4

end AdaptiveRefresh.Main.RAMImplementation

end

set_option maxHeartbeats 3000000 in
theorem solution : (type_of% (@AdaptiveRefresh.Main.RAMImplementation.counterContractCode_correct)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.degreeVertexUpdateCode_correct)) ∧
    (type_of% (@AdaptiveRefresh.Main.RAMImplementation.refreshPostCode_correct)) :=
  ⟨@AdaptiveRefresh.Main.RAMImplementation.counterContractCode_correct,
    @AdaptiveRefresh.Main.RAMImplementation.degreeVertexUpdateCode_correct,
    @AdaptiveRefresh.Main.RAMImplementation.refreshPostCode_correct⟩


