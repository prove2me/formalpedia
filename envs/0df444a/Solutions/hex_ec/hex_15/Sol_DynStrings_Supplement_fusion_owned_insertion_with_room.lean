-- Prove2me | solution 1 for DynStrings.Supplement.fusion_owned_insertion_with_room
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-04T15:08:03.388478+00:00
-- url     : https://prove2.me/submissions/91b7702b-c479-4a97-ac04-fa207293a18d

import Definitions.hex_51.hex_2f.Def_DynStrings_Supplement_FusionOwnedInsertion
import Theorems.hex_c7.hex_1e.Thm_DynStrings_Supplement_fusion_tree_route_to_edit_leaf
import Theorems.hex_82.hex_4d.Thm_DynStrings_Supplement_fusion_writable_leaf_insert_with_room

set_option Elab.async false

namespace DynStrings.Supplement.FusionFields

private def flagWord (width : ℕ) (flags : List Bool) : ℕ :=
  pack width (flags.map fun b => if b then 2 ^ (width - 1) else 0)

private def matchFlags (query : ℕ) (bs cs : List ℕ) : List Bool :=
  bs.zipWith (fun b c => decide (rowMatches query b c)) cs

private def rankFlags (query : ℕ) (xs : List ℕ) : List Bool :=
  xs.map fun x => decide (x < query)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Skip one field at the split and rejoin the suffix with the prefix.
Input registers hold the packed word, split bit, and width. -/
def erasePackedRow : Program :=
  [.const 4 1, .bin .shl 5 4 1, .bin .sub 5 5 4, .bin .and 5 0 5,
   .bin .add 6 1 2, .bin .shr 6 0 6, .bin .shl 6 6 1, .bin .add 0 6 5, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- The coefficient on the diagonal indexed by t in the product of two
radix expansions. -/
def blockCoeff (a b : ℕ) (f g : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ ij ∈ (Finset.range a ×ˢ Finset.range b).filter (fun ij => ij.1 + ij.2 = t),
    f ij.1 * g ij.2

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

/-- A set bit is represented by a one at the corresponding field's
least significant position. -/
def spreadBits (width : ℕ) (indices : Finset ℕ) : ℕ :=
  ∑ i ∈ indices, 2 ^ (width * i)

/-- Collect the bits after scattering them into separately spaced fields. -/
def collectBits (width count x : ℕ) : ℕ :=
  ((x * collector width count) >>> (width * (count - 1))) &&& (2 ^ count - 1)

/-- Collect the spaced bits using registers for the input, multiplier,
target field offset, and the final low-bit mask. -/
def collectPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement

@[simp] theorem Mem.putWords_heap {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).heap = m.heap := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_next {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).next = m.next := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.putWords_coin {w : ℕ} (m : Mem w) (start : ℕ) (xs : List ℕ) :
    (m.putWords start xs).coin = m.coin := by
  induction xs generalizing m start <;> simp [Mem.putWords, *, Mem.setReg]

@[simp] theorem Mem.setReg_self_value {w : ℕ} (m : Mem w) (r : ℕ) :
    m.setReg r (m.regs r) = m := by
  cases m
  simp [Mem.setReg, Function.update_eq_self]

end DynStrings.Supplement

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

@[simp] theorem mem_bitSupport {x i : ℕ} : i ∈ bitSupport x ↔ x.testBit i = true := by
  simp [bitSupport]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

theorem agreeAbove.symm {a b p : ℕ} (h : agreeAbove a b p) : agreeAbove b a p :=
  fun i hi => (h i hi).symm

theorem agreeAbove.trans {a b c p : ℕ} (ha : agreeAbove a b p) (hb : agreeAbove b c p) :
    agreeAbove a c p := fun i hi => (ha i hi).trans (hb i hi)

private theorem xor_ne_zero {a b : ℕ} (h : a ≠ b) : a ^^^ b ≠ 0 := by
  intro he
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  have hbit := congrArg (fun v : ℕ => v.testBit i) he
  simp only [Nat.testBit_xor, Nat.zero_testBit] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_symm (a b : ℕ) : branchBit a b = branchBit b a := by
  unfold branchBit
  rw [Nat.xor_comm]

theorem differ_at_branch {a b : ℕ} (h : a ≠ b) :
    a.testBit (branchBit a b) ≠ b.testBit (branchBit a b) := by
  have hbit := Nat.testBit_log2 (xor_ne_zero h)
  change (a ^^^ b).testBit (branchBit a b) = true at hbit
  intro he
  rw [Nat.testBit_xor, he] at hbit
  simp at hbit

theorem agree_above_branch (a b : ℕ) : agreeAbove a b (branchBit a b) := by
  intro i hi
  have hn : a ^^^ b < 2 ^ i :=
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi)
  have hbit := Nat.testBit_lt_two_pow hn
  rw [Nat.testBit_xor] at hbit
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem branchBit_eq {a b j : ℕ} (ha : agreeAbove a b j) (hd : a.testBit j ≠ b.testBit j) :
    branchBit a b = j := by
  have hne : a ≠ b := fun he => hd (he ▸ rfl)
  have hb := differ_at_branch hne
  apply le_antisymm
  · by_contra! htop
    exact hb (ha _ htop)
  · by_contra! hlow
    exact hd (agree_above_branch _ _ _ hlow)

/-- The key of least XOR distance from the query follows all of the
query's branches. This proves existence without any machine assumption. -/
theorem exists_match (keys : Finset ℕ) (hkeys : keys.Nonempty) (query : ℕ) :
    ∃ key, Matches keys query key := by
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image keys (fun key => query ^^^ key) hkeys
  refine ⟨y, hy, ?_⟩
  intro z hz hzy
  let j := branchBit y z
  have hdiff : y.testBit j ≠ z.testBit j := differ_at_branch hzy.symm
  have ha : agreeAbove y z j := agree_above_branch _ _
  by_contra hno
  change query.testBit j ≠ y.testBit j at hno
  have hqz : query.testBit j = z.testBit j := by
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> cases hz' : z.testBit j <;> simp_all
  have hsmall : (query ^^^ z).testBit j = false := by simp [Nat.testBit_xor, hqz]
  have hlarge : (query ^^^ y).testBit j = true := by
    rw [Nat.testBit_xor]
    cases hq : query.testBit j <;> cases hy' : y.testBit j <;> simp_all
  have hbetter : query ^^^ z < query ^^^ y := by
    apply Nat.lt_of_testBit j hsmall hlarge
    intro i hi
    simp only [Nat.testBit_xor, ha i hi]
  exact (Nat.not_lt_of_ge (hmin z hz)) hbetter

/-- At the first discrepancy between a query and its matched key, all
keys with the same higher prefix take the matched key's direction. -/
theorem block_direction {keys : Finset ℕ} {query y z : ℕ}
    (hy : Matches keys query y) (hz : z ∈ keys) (hneq : query ≠ y)
    (hpr : agreeAbove y z (branchBit query y)) :
    y.testBit (branchBit query y) = z.testBit (branchBit query y) := by
  by_contra hbit
  have he : y ≠ z := fun he => hbit (he ▸ rfl)
  have hbranch := branchBit_eq hpr hbit
  exact differ_at_branch hneq (hbranch ▸ hy.2 z hz he.symm)

open Classical in
private theorem changed_branch {keys : Finset ℕ} {query first key : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    let j := branchBit query first
    if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first := by
  classical
  let j := branchBit query first
  have hqf : query ≠ first := fun e => hq (e.symm ▸ hfirst.1)
  have hqk : query ≠ key := fun e => hq (e.symm ▸ hk)
  have hPrefix : agreeAbove query first j := agree_above_branch _ _
  change (if agreeAbove first key j then branchBit key query = j
    else j < branchBit key first ∧ branchBit key query = branchBit key first)
  by_cases hsame : agreeAbove first key j
  · rw [if_pos hsame]
    have hbit := block_direction hfirst hk hqf hsame
    apply branchBit_eq (hsame.symm.trans hPrefix.symm)
    intro he
    exact differ_at_branch hqf (he.symm.trans hbit.symm)
  · rw [if_neg hsame]
    have hj : j < branchBit key first := by
      by_contra! hle
      exact hsame (fun b hb => (agree_above_branch _ _ b (hle.trans_lt hb)).symm)
    refine ⟨hj, ?_⟩
    apply branchBit_eq
    · exact fun i hi => (agree_above_branch _ _ i hi).trans (hPrefix i (hj.trans hi)).symm
    · intro he
      have hne : key ≠ first := by
        intro hkf
        exact hsame fun _ _ => by rw [hkf]
      exact differ_at_branch hne (he.trans (hPrefix _ hj))

open Classical in
/-- Inserting a fresh key changes old rows only in the discrepancy
column and only in the corresponding prefix block. -/
theorem cares_insert_existing {keys : Finset ℕ} {query first key bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) (hk : key ∈ keys) :
    Cares (insert query keys) key bit ↔ Cares keys key bit ∨
      (bit = branchBit query first ∧ agreeAbove first key (branchBit query first)) := by
  classical
  let j := branchBit query first
  have hne : query ≠ key := fun e => hq (e.symm ▸ hk)
  constructor
  · rintro ⟨z, hz, hzk, hr⟩
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      have h := changed_branch hfirst hq hk
      by_cases habove : agreeAbove first key j
      · have he : branchBit key query = j := by simpa only [j, if_pos habove] using h
        exact Or.inr ⟨hr.symm.trans he, habove⟩
      · have he : j < branchBit key first ∧ branchBit key query = branchBit key first := by
          simpa only [j, if_neg habove] using h
        have hne' : first ≠ key := by
          intro ht
          exact habove (fun _ _ => by rw [ht])
        exact Or.inl ⟨first, hfirst.1, hne', he.2.symm.trans hr⟩
    · exact Or.inl ⟨z, hz, hzk, hr⟩
  · rintro (⟨z, hz, hzk, hr⟩ | ⟨rfl, ha⟩)
    · exact ⟨z, Finset.mem_insert_of_mem hz, hzk, hr⟩
    · have he : branchBit key query = j := by
        simpa only [j, if_pos ha] using changed_branch hfirst hq hk
      exact ⟨query, Finset.mem_insert_self _ _, hne, he⟩

open Classical in
/-- The new row takes the new branch, inherits the old match's tested
positions above it, and has no tests below it. -/
theorem cares_insert_new {keys : Finset ℕ} {query first bit : ℕ}
    (hfirst : Matches keys query first) (hq : query ∉ keys) :
    Cares (insert query keys) query bit ↔ bit = branchBit query first ∨
      (branchBit query first < bit ∧ Cares keys first bit) := by
  classical
  let j := branchBit query first
  have hne : first ≠ query := fun e => hq (e ▸ hfirst.1)
  constructor
  · rintro ⟨z, hz, hzq, hr⟩
    have hz' := (Finset.mem_insert.mp hz).resolve_left hzq
    have h := changed_branch hfirst hq hz'
    rw [branchBit_symm query z] at hr
    by_cases habove : agreeAbove first z j
    · have he : branchBit z query = j := by simpa only [j, if_pos habove] using h
      exact Or.inl (hr.symm.trans he)
    · have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg habove] using h
      have hzfirst : z ≠ first := by
        intro ht
        exact habove (fun _ _ => by rw [ht])
      have hzbit : branchBit first z = bit :=
        (branchBit_symm first z).trans (he.2.symm.trans hr)
      exact Or.inr ⟨he.1.trans_eq ((branchBit_symm z first).trans hzbit), z, hz', hzfirst, hzbit⟩
  · rintro (rfl | ⟨hj, z, hz, hzf, hzbit⟩)
    · exact ⟨first, Finset.mem_insert_of_mem hfirst.1, hne, rfl⟩
    · have hd : ¬ agreeAbove first z j := by
        intro ha
        exact differ_at_branch (fun e => hzf e.symm) (ha _ (hzbit.symm ▸ hj))
      have he : j < branchBit z first ∧ branchBit z query = branchBit z first := by
        simpa only [j, if_neg hd] using changed_branch hfirst hq hz
      exact ⟨z, Finset.mem_insert_of_mem hz, fun e => hq (e ▸ hz),
        (branchBit_symm query z).trans (he.2.trans ((branchBit_symm z first).trans hzbit))⟩

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

/-- The first multiplication of the final reordering step. Every selected
input bit is moved into the low position of its own wide guard field. -/
def scatterBits (width offset x : ℕ) (positions : List ℕ) : ℕ :=
  ((x * pack width (positions.map fun p => 2 ^ (offset - p))) >>> offset) &&&
    ones width positions.length

/-- The registers contain the packed input, the packed multiplier, the
target bit offset, and the repeated low-bit mask. -/
def scatterPackedBits : Program :=
  [.bin .mul 0 0 1, .bin .shr 0 0 2, .bin .and 0 0 3, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- The indices of the one bits, in the order used by the packed rows. -/
def selectedIndices (flags : List Bool) : Finset ℕ :=
  (Finset.range flags.length).filter (fun i => (flags[i]?.getD false) = true)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement

def offsetConfig {w : ℕ} (base : ℕ) (c : Config w) : Config w :=
  { c with pc := base + c.pc }

private theorem lookup_relocated (pre code post : Program) (pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.relocated pre.length) ++ post)[pre.length + pc]? =
      code[pc]?.map (Instr.relocated pre.length) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hm : pc < (code.map (Instr.relocated pre.length)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hm, List.getElem?_map]

/-- A relocated instruction has exactly the same register and heap
effect with or without surrounding code. -/
theorem step_relocated {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (c : Config w) (hpc : c.status = .running → c.pc < code.length) :
    step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  rcases c with ⟨pc, mem, status⟩
  by_cases hc : status = .running
  · subst status
    have hp : pc < code.length := hpc rfl
    have hf := lookup_relocated pre code post pc hp
    have lookup : code[pc]? = some code[pc] := List.getElem?_eq_getElem hp
    rw [lookup, Option.map_some] at hf
    simp only [step, offsetConfig, ne_eq, eq_self, not_true_eq_false, ↓reduceIte, hf, lookup]
    cases code[pc] <;> simp only [Instr.relocated, Nat.add_assoc]
    all_goals repeat first | rfl | (split <;> (try simp_all [Nat.add_assoc]))
  · simp [step, hc, offsetConfig]

private theorem lookup_linked (pre code post : Program) (r dst pc : ℕ) (hpc : pc < code.length) :
    (pre ++ code.map (Instr.linked pre.length r dst) ++ post)[pre.length + pc]? =
      some (Instr.linked pre.length r dst code[pc]) := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _)]
  have hmap : pc < (code.map (Instr.linked pre.length r dst)).length := by simpa using hpc
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hmap, List.getElem?_map,
    List.getElem?_eq_getElem hpc]
  rfl

theorem step_linked_before_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hbefore : (step junk code ω c).status ≠ .halted) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) =
      offsetConfig pre.length (step junk code ω c) := by
  by_cases hr : c.status = .running
  · have old := List.getElem?_eq_getElem hp
    have hnot : code[c.pc] ≠ .halt := by
      intro hh
      exact hbefore (by simp [step, hr, old, hh])
    have hlink : Instr.linked pre.length r dst code[c.pc] = Instr.relocated pre.length code[c.pc] := by
      cases he : code[c.pc] with
      | halt => exact False.elim (hnot he)
      | _ => rfl
    have new := lookup_linked pre code post r dst c.pc hp
    have relocated := lookup_relocated pre code post c.pc hp
    rw [old, Option.map_some] at relocated
    have same : step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) =
        step junk (pre ++ code.map (Instr.relocated pre.length) ++ post) ω
          (offsetConfig pre.length c) := by
      simp only [step, offsetConfig, new, hlink, relocated]
    exact same.trans (step_relocated junk ω pre code post c (fun _ => hp))
  · simp [step, offsetConfig, hr]

theorem step_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (hp : c.pc < code.length)
    (hrun : c.status = .running) (hretn : (step junk code ω c).status = .halted)
    (hreg : c.mem.regs r ≠ .word 0) :
    step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) = ⟨dst, (step junk code ω c).mem, .running⟩ := by
  have old := List.getElem?_eq_getElem hp
  obtain ⟨ins, hins⟩ : ∃ ins, code[c.pc]? = some ins := ⟨code[c.pc], old⟩
  have hh : ins = .halt := by
    cases ins <;> simp [step, hrun, hins] at hretn ⊢
    all_goals repeat first | (solve | simp_all) | split at hretn
  subst ins
  have hi : code[c.pc] = .halt := Option.some.inj (old.symm.trans hins)
  have new := lookup_linked pre code post r dst c.pc hp
  rw [hi] at new
  simp only [step, offsetConfig, hrun, ne_eq, eq_self, not_true_eq_false, ↓reduceIte,
    hins, new, Instr.linked, if_neg hreg]

/-- Execute an independently verified fragment up to its first halt.
The linked version returns to the caller at that step with the same
memory, register values, and coin position. -/
theorem run_linked_return {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst : ℕ) (c : Config w) (n : ℕ)
    (hpc : ∀ k ≤ n, (run junk code ω c k).pc < code.length)
    (hrun : ∀ k ≤ n, (run junk code ω c k).status = .running)
    (hhalt : (run junk code ω c (n + 1)).status = .halted)
    (hreg : (run junk code ω c n).mem.regs r ≠ .word 0) :
    run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
        (offsetConfig pre.length c) (n + 1) =
      ⟨dst, (run junk code ω c (n + 1)).mem, .running⟩ := by
  have heq (k : ℕ) (hk : k ≤ n) :
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) k =
        offsetConfig pre.length (run junk code ω c k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
            (offsetConfig pre.length c) k) =
          offsetConfig pre.length (step junk code ω (run junk code ω c k))
      rw [ih (Nat.le_of_succ_le hk)]
      exact step_linked_before_return junk ω pre code post r dst _ (hpc k (Nat.le_of_succ_le hk))
        (by
          have hh := hrun (k + 1) hk
          simp only [run, Function.iterate_succ_apply'] at hh
          rw [show (step junk code ω (run junk code ω c k)).status = .running from hh]
          decide)
  simp only [run, Function.iterate_succ_apply']
  change step junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
    (run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
      (offsetConfig pre.length c) n) =
      ⟨dst, (step junk code ω (run junk code ω c n)).mem, .running⟩
  rw [heq n le_rfl]
  refine step_linked_return junk ω pre code post r dst _ (hpc n le_rfl) (hrun n le_rfl) ?_ hreg
  simpa only [run, Function.iterate_succ_apply'] using hhalt

/-- The ordinary fall-through and every branch destination stay inside
the fragment until it executes an explicit halt. -/
def Instr.inside (len pc : ℕ) : Instr → Prop
  | .halt => True
  | .bnz _ dst => pc + 1 < len ∧ dst < len
  | _ => pc + 1 < len

def ClosedFragment (code : Program) : Prop :=
  ∀ (pc : ℕ) (h : pc < code.length), code[pc].inside code.length pc

/-- Registers changed by an instruction. Heap writes do not change any
register except the destination of allocation. -/
def Instr.destination : Instr → Option ℕ
  | .const d _ | .mov d _ | .bin _ d _ _ | .msb d _ | .eq d _ _ | .load d _ _ |
    .alloc d _ | .unif d _ => some d
  | _ => none

def PrivateRegister (code : Program) (r : ℕ) : Prop :=
  ∀ ins ∈ code, ins.destination ≠ some r

private theorem step_inside {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} (hsafe : ClosedFragment code) (c : Config w) (h : c.pc < code.length) :
    (step junk code ω c).pc < code.length := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    change pc < code.length at h
    obtain ⟨ins, old⟩ : ∃ ins, code[pc]? = some ins := ⟨code[pc], List.getElem?_eq_getElem h⟩
    have hi : code[pc] = ins := Option.some.inj ((List.getElem?_eq_getElem h).symm.trans old)
    have hc := hsafe pc h
    rw [hi] at hc
    cases ins <;> simp [step, old, Instr.inside] at hc ⊢
    all_goals repeat first | exact h | exact hc | exact hc.1 | exact hc.2 | split
  · simpa [step, hr] using h

private theorem step_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) :
    (step junk code ω c).mem.regs r = c.mem.regs r := by
  rcases c with ⟨pc, m, s⟩
  by_cases hr : s = .running
  · subst s
    cases h : code[pc]? with
    | none => simp [step, h]
    | some ins =>
      have hd := hreg ins (List.mem_of_getElem? h)
      cases ins <;> simp [step, h, Instr.destination] at hd ⊢
      all_goals repeat first | rfl | (solve | simp [Mem.setReg, Ne.symm hd, Function.update]) | split
  · simp [step, hr]

theorem run_private_register {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {r : ℕ} (hreg : PrivateRegister code r) (c : Config w) (k : ℕ) :
    (run junk code ω c k).mem.regs r = c.mem.regs r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, Function.iterate_succ_apply']
    exact (step_private_register junk ω hreg _).trans ih

private theorem run_stops_permanently {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (code : Program) (c : Config w) (hc : c.status ≠ .running) (n : ℕ) :
    run junk code ω c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run, Function.iterate_succ_apply']
    change step junk code ω (run junk code ω c n) = c
    rw [ih]
    simp [step, hc]

/-- A closed fragment that halts can be linked from its proven standalone
contract. No instruction in the fragment may write the reserved register. -/
theorem link_halting_fragment {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (pre code post : Program) (r dst T : ℕ) (c : Config w)
    (hpc : c.pc < code.length) (hc : c.status = .running)
    (hsafe : ClosedFragment code) (hpriv : PrivateRegister code r)
    (hnonzero : c.mem.regs r ≠ .word 0) (hhalt : (run junk code ω c T).status = .halted) :
    ∃ t ≤ T,
      run junk (pre ++ code.map (Instr.linked pre.length r dst) ++ post) ω
          (offsetConfig pre.length c) t =
        ⟨dst, (run junk code ω c T).mem, .running⟩ := by
  let H : Halts junk code ω c := ⟨T, hhalt⟩
  let t := Nat.find H
  have htime : t ≤ T := Nat.find_min' H hhalt
  have hfix : (run junk code ω c t).status = .halted := Nat.find_spec H
  have hrun (k : ℕ) (hk : k < t) : (run junk code ω c k).status = .running := by
    let ck := run junk code ω c k
    by_contra hn
    have hsplit : run junk code ω c t = run junk code ω ck (t - k) := by
      have hsum : k + (t - k) = t := by omega
      conv_lhs => rw [← hsum]
      simp only [ck, run, Function.iterate_add_apply, Nat.add_comm k (t - k)]
    rw [hsplit, run_stops_permanently junk ω code ck hn] at hfix
    exact Nat.not_le_of_lt hk (Nat.find_min' H hfix)
  have hpc' (k : ℕ) : (run junk code ω c k).pc < code.length := by
    induction k with
    | zero => exact hpc
    | succ k ih =>
      simp only [run, Function.iterate_succ_apply']
      exact step_inside junk ω hsafe _ ih
  have hfinal : (run junk code ω c t).mem = (run junk code ω c T).mem := by
    have hsum : t + (T - t) = T := by omega
    conv_rhs => rw [← hsum]
    have hstep : run junk code ω c (t + (T - t)) =
        run junk code ω (run junk code ω c t) (T - t) := by
      simp only [run, Function.iterate_add_apply, Nat.add_comm t (T - t)]
    have hstop : (run junk code ω c t).status ≠ .running := by rw [hfix]; decide
    rw [hstep, run_stops_permanently junk ω code (run junk code ω c t) hstop]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 from by
    intro hzero
    rw [hzero] at hfix
    have hzero' : c.status = .halted := hfix
    rw [hc] at hzero'
    contradiction)
  refine ⟨t, htime, ?_⟩
  rw [← hfinal]
  have hh : (run junk code ω c (k + 1)).status = .halted := by simpa only [hk] using hfix
  simpa only [hk, Nat.succ_eq_add_one] using run_linked_return junk ω pre code post r dst c k
    (fun j _ => hpc' j) (fun j hj => hrun j (by omega)) hh
    (fun Hzero => hnonzero ((run_private_register junk ω hpriv c k).symm.trans Hzero))

end DynStrings.Supplement

namespace DynStrings.Supplement

private instance (len pc : ℕ) (ins : Instr) : Decidable (ins.inside len pc) := by
  cases ins <;> unfold Instr.inside <;> infer_instance

def checkLinkedFragment (code : Program) (ret : ℕ) : Bool :=
  let len := code.length
  code.zipIdx.all fun p => decide (p.1.inside len p.2 ∧ p.1.destination ≠ some ret)

theorem checkLinkedFragment_sound {code : Program} {ret : ℕ}
    (h : checkLinkedFragment code ret = true) : ClosedFragment code ∧ PrivateRegister code ret := by
  have valid (ins : Instr) (pc : ℕ) (hm : (ins, pc) ∈ code.zipIdx) :
      ins.inside code.length pc ∧ ins.destination ≠ some ret :=
    of_decide_eq_true (List.all_eq_true.mp h (ins, pc) hm)
  constructor
  · intro pc hp
    exact (valid code[pc] pc (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp))).1
  · intro ins hm
    obtain ⟨pc, hp, rfl⟩ := List.mem_iff_getElem.mp hm
    exact (valid code[pc] pc (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp))).2

/-- The compositional time and state certificate of a linked sequence.
Every individual run is the corresponding verified standalone fragment. -/
inductive FragmentSequenceTrace {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ) :
    List Program → ℕ → Mem w → Mem w → Prop where
  | nil (m : Mem w) : FragmentSequenceTrace junk ω ret [] 0 m m
  | cons {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
      (hpc : 0 < code.length) (closed : ClosedFragment code)
      (priv : PrivateRegister code ret) (hreg : m.regs ret ≠ .word 0)
      (halting : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
      (tail : FragmentSequenceTrace junk ω ret rest T
        (run junk code ω ⟨0, m, .running⟩ t).mem out) :
      FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out

theorem FragmentSequenceTrace.consChecked {w : ℕ} {junk : ℕ → ℕ → BitVec w} {ω : Coins}
    {ret : ℕ} {code : Program} {rest : List Program} {m out : Mem w} {t T : ℕ}
    (h : checkLinkedFragment code ret = true) (hne : 0 < code.length)
    (hret : m.regs ret ≠ .word 0) (hs : (run junk code ω ⟨0, m, .running⟩ t).status = .halted)
    (tail : FragmentSequenceTrace junk ω ret rest T (run junk code ω ⟨0, m, .running⟩ t).mem out) :
    FragmentSequenceTrace junk ω ret (code :: rest) (t + T) m out := by
  obtain ⟨hpc, hreg⟩ := checkLinkedFragment_sound h
  exact .cons hne hpc hreg hret hs tail

theorem run_add_steps {w : ℕ} (junk : ℕ → ℕ → BitVec w) (P : Program) (ω : Coins)
    (c : Config w) (a b : ℕ) :
    run junk P ω c (a + b) = run junk P ω (run junk P ω c a) b := by
  rw [Nat.add_comm, run, Function.iterate_add_apply]
  rfl

theorem FragmentSequenceTrace.link {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out)
    (pre post : Program) :
    let fragment := linkSequence ret pre.length codes
    ∃ s ≤ T, run junk (pre ++ fragment ++ post) ω ⟨pre.length, m, .running⟩ s =
      ⟨pre.length + fragment.length, out, .running⟩ := by
  induction trace generalizing pre with
  | nil m =>
    exact ⟨0, Nat.zero_le _, rfl⟩
  | @cons code rest m out t T hp hs hr hreg hhalt tail ih =>
    let head := code.map (Instr.linked pre.length ret (pre.length + code.length))
    let pr := pre ++ head
    let suffix := linkSequence ret pr.length rest
    have hprefix : pr.length = pre.length + code.length := by simp [pr, head]
    obtain ⟨a, ha, hrun⟩ := link_halting_fragment junk ω pre code (suffix ++ post)
      ret (pre.length + code.length) t ⟨0, m, .running⟩ hp rfl hs hr hreg hhalt
    have hrun' : run junk ((pr ++ suffix) ++ post) ω ⟨pre.length, m, .running⟩ a =
        ⟨pr.length, (run junk code ω ⟨0, m, .running⟩ t).mem, .running⟩ := by
      simpa only [List.append_assoc, offsetConfig, Nat.add_zero, pr, head, hprefix] using hrun
    obtain ⟨b, hb, htail⟩ := ih pr
    have hbody : linkSequence ret pre.length (code :: rest) = head ++ suffix := by
      dsimp only [linkSequence, suffix]
      rw [hprefix]
    have hfinal : pr.length + suffix.length =
        pre.length + (linkSequence ret pre.length (code :: rest)).length := by
      rw [hbody]
      simp only [pr, List.length_append, Nat.add_assoc]
    refine ⟨a + b, Nat.add_le_add ha hb, ?_⟩
    have hjoin : pre ++ linkSequence ret pre.length (code :: rest) ++ post =
        pr ++ suffix ++ post := by
      rw [hbody]
      simp only [pr, List.append_assoc]
    rw [hjoin, run_add_steps, hrun', ← hfinal]
    exact htail

/-- Check that every register written by a fragment is below the boundary. -/
def writesBelow (code : Program) (bound : ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun i => decide (i < bound))).getD true

theorem writesBelow_private {code : Program} {bound r : ℕ}
    (h : writesBelow code bound = true) (hr : bound ≤ r) :
    PrivateRegister code r := by
  intro ins hi he
  have ht := List.all_eq_true.mp h ins hi
  rw [he, Option.map_some, Option.getD_some, decide_eq_true_eq] at ht
  exact Nat.not_lt_of_ge hr ht

theorem run_preserves_high {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {code : Program} {bound : ℕ} (h : writesBelow code bound = true)
    (c : Config w) (t : ℕ) (r : ℕ) (hr : bound ≤ r) :
    (run junk code ω c t).mem.regs r = c.mem.regs r :=
  run_private_register junk ω (writesBelow_private h hr) c t

/-- A finite write-set check supplies frame conditions even for routines
with occasional writes to high registers. -/
def writesAmong (code : Program) (registers : List ℕ) : Bool :=
  code.all fun ins => (ins.destination.map (fun j => decide (j ∈ registers))).getD true

theorem run_stable {w : ℕ} (junk : ℕ → ℕ → BitVec w) (code : Program) (ω : Coins)
    (c : Config w) (h : c.status ≠ .running) (t : ℕ) :
    run junk code ω c t = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add_steps, ih]
    simpa only [run, Function.iterate_one] using (show step junk code ω c = c by simp [step, h])


/-- Add a final halt and pad the time bound of an independently
verified sequence at any program address. -/
theorem FragmentSequenceTrace.haltAt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) (pre : Program) :
    let body := linkSequence ret pre.length codes
    run junk (pre ++ body ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
      ⟨pre.length + body.length, out, .halted⟩ := by
  intro body
  let code := pre ++ body
  obtain ⟨s, hs, he⟩ := trace.link junk ω ret pre [.halt]
  have hstep : step junk (code ++ [.halt]) ω ⟨code.length, out, .running⟩ =
      ⟨code.length, out, .halted⟩ := by
    have hi : (code ++ [.halt])[code.length]? = some .halt := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    simp [step, hi]
  have he' : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ s =
      ⟨code.length, out, .running⟩ := by
    simpa only [code, List.length_append, body] using he
  have hrun : run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (s + 1) =
      ⟨code.length, out, .halted⟩ := by
    rw [run_add_steps, he']
    exact hstep
  change run junk (code ++ [.halt]) ω ⟨pre.length, m, .running⟩ (T + 1) =
    ⟨pre.length + body.length, out, .halted⟩
  rw [show T + 1 = (s + 1) + ((T + 1) - (s + 1)) by omega, run_add_steps, hrun,
    run_stable _ _ _ _ (by change Status.halted ≠ Status.running; decide)]
  simp only [code, List.length_append]

theorem FragmentSequenceTrace.halt {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (ret : ℕ)
    {codes : List Program} {T : ℕ} {m out : Mem w}
    (trace : FragmentSequenceTrace junk ω ret codes T m out) :
    let code := linkSequence ret 0 codes
    run junk (code ++ [.halt]) ω ⟨0, m, .running⟩ (T + 1) =
      ⟨code.length, out, .halted⟩ := by
  simpa only [List.nil_append, List.length_nil, Nat.zero_add] using trace.haltAt junk ω ret []

end DynStrings.Supplement

namespace DynStrings.Supplement

namespace FusionFields

attribute [local irreducible] run

open scoped BigOperators

end FusionFields
end DynStrings.Supplement

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionReady.copy {w : ℕ} {a b : Mem w} {L : ProjectionLayout} {x : ℕ}
    (h : ProjectionReady a L x) (hreg : ∀ r, 10 ≤ r → b.regs r = a.regs r) :
    ProjectionReady b L x := by
  constructor
  · intro i hi
    rw [hreg _ (Nat.le_add_right ..)]
    exact h.first i hi
  · intro i hi
    rw [hreg _ (by omega)]
    exact h.second i hi
  · rw [hreg _ (by decide), h.mask]
  · rw [hreg _ (by decide), h.input]
  · rw [hreg _ (by decide)]
    exact h.ret

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem KeyBlock.copy {w : ℕ} {a b : Mem w} {addr : ℕ} {keys : List ℕ}
    (h : KeyBlock a addr keys) (he : b.heap = a.heap) : KeyBlock b addr keys := by
  constructor
  · rw [he]
    exact h.contents
  · exact h.word_fit

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

/-- A zero result applies to the empty table. Otherwise the row has
the unique key matching the query in the compressed trie. -/
def MatchAnswer {w : ℕ} (keys : List ℕ) (x : ℕ) (out : Val w) : Prop :=
  (keys = [] ∧ out = .word 0) ∨
    ∃ (i : ℕ) (hi : i < keys.length), out = .word (BitVec.ofNat w (i + 1)) ∧
      FusionTrie.Matches keys.toFinset x keys[i]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

def shiftBandDigit (right : Bool) (d x : ℕ) : ℕ :=
  if right then x >>> d else x <<< d

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

def keepBelow (i x : ℕ) : ℕ := x &&& (2 ^ i - 1)

def keepAtOrAbove (i x : ℕ) : ℕ := x ^^^ keepBelow i x

def insertZeroBit (i x : ℕ) : ℕ := keepBelow i x ^^^ (keepAtOrAbove i x <<< 1)

def insertPackedZeroColumn : Program :=
  [.const 3 1, .bin .shl 4 3 1, .bin .sub 4 4 3, .bin .mul 4 4 2,
   .bin .and 5 0 4, .bin .xor 0 0 5, .bin .shl 0 0 3, .bin .xor 0 5 0, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

theorem blockSizes_congr {w : ℕ} {a b : Mem w} (h : a.heap = b.heap) :
    blockSizes a = blockSizes b := by
  unfold blockSizes
  rw [h]


theorem SlottedKeyBlock.copy {w : ℕ} {m n : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) (he : n.heap = m.heap) :
    SlottedKeyBlock n addr slots keys := ⟨by rw [he]; exact h.contents, h.distinct, h.wordFit⟩

theorem SlottedKeyBlock.length_eq {w : ℕ} {m : Mem w} {addr : ℕ} {slots keys : List ℕ}
    (h : SlottedKeyBlock m addr slots keys) : slots.length = keys.length := by
  obtain ⟨_, _, _, hl⟩ := h.contents
  exact hl.length_eq

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- The mutable row matrices and rank-order slot list describe the same
keys, and the projection descriptor supplies the current column order. -/
structure SlottedLookupReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys slots : List ℕ) (addr r s x : ℕ) : Prop where
  project : ProjectionReady m L x
  rows : WordBundle m 21 (fixedMatchWords keys L.positions r)
  keyPointer : m.regs 29 = .ptr addr
  outerReturn : m.regs 31 ≠ .word 0
  slotWord : m.regs 33 = .word (BitVec.ofNat w (pack s slots))
  slotWidth : m.regs 34 = .word (BitVec.ofNat w s)
  keyBlock : SlottedKeyBlock m addr slots keys

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

private theorem filter_length_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    (keys.filter fun x => decide (x < keys[i])).length = i := by
  induction keys generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    cases i with
    | zero =>
      have hnone : (tail.filter fun x => decide (x < head)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a ha
        simpa using (Nat.not_lt_of_le (hhead a ha).le)
      simp [hnone]
    | succ i =>
      have hi' : i < tail.length := by simpa using hi
      have hfirst := hhead tail[i] (List.getElem_mem hi')
      have he := ih htail i hi'
      simp [List.getElem_cons_succ, hfirst, he]

/-- A row in strict order has its physical row number as strict rank. -/
theorem strict_rank_at_row (keys : List ℕ) (h : keys.Pairwise (· < ·))
    (i : ℕ) (hi : i < keys.length) :
    keyRank keys.toFinset keys[i] = i := by
  unfold keyRank
  have hnd : keys.Nodup := h.imp (fun hab => Nat.ne_of_lt hab)
  let p := fun (a : ℕ) => decide (a < keys[i])
  have he : (keys.filter p).toFinset = keys.toFinset.filter (· < keys[i]) := by
    ext a
    simp [p]
  rw [← he, List.toFinset_card_of_nodup (hnd.filter p)]
  exact filter_length_row keys h i hi

/-- Form the second query by taking the extreme bits below the first
mismatch. An exact hit leaves the query unchanged. -/
def secondRankQuery (x first : ℕ) : ℕ :=
  if first < x then setBelow x (branchBit x first) else clearBelow x (branchBit x first)

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- A later fragment may reuse all query parameters after changing
scratch registers and leaving the key storage intact. -/
theorem SlottedLookupReady.copy {w : ℕ} {m n : Mem w} {L : ProjectionLayout}
    {keys slots : List ℕ} {addr r s x : ℕ}
    (h : SlottedLookupReady m L keys slots addr r s x) (hm : n.heap = m.heap)
    (hr : ∀ j, 10 ≤ j → n.regs j = m.regs j) :
    SlottedLookupReady n L keys slots addr r s x := by
  refine ⟨h.project.copy hr, ?_, ?_, ?_, ?_, ?_, h.keyBlock.copy hm⟩
  · intro i hi
    rw [hr _ (by omega)]
    exact h.rows i hi
  · rw [hr _ (by decide)]; exact h.keyPointer
  · rw [hr _ (by decide)]; exact h.outerReturn
  · rw [hr _ (by decide)]; exact h.slotWord
  · rw [hr _ (by decide)]; exact h.slotWidth

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

def outsidePack (b n mask skip : ℕ) (shift : ℕ → ℕ) : ℕ :=
  ∑ j ∈ (Finset.range n).erase skip, blockBits b mask j <<< shift j

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

attribute [local irreducible] run

def outsideShiftWord (L : ProjectionLayout) (skip : ℕ) : ℕ :=
  shiftWord L.blockWidth L.pairs (Function.update (fun i => 2 ^ L.shift i) skip 0)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

open scoped BigOperators

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

theorem ProjectionRepairReady.copy {w : ℕ} {a b : Mem w} {L : ProjectionLayout} {p r n : ℕ}
    (h : ProjectionRepairReady a L p r n) (he : ∀ i, 20 ≤ i → b.regs i = a.regs i) :
    ProjectionRepairReady b L p r n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.weights
  · rw [he _ (by decide)]; exact h.blockWidth
  · rw [he _ (by decide)]; exact h.pairs
  · rw [he _ (by decide)]; exact h.newBit
  · rw [he _ (by decide)]; exact h.evenMask
  · rw [he _ (by decide)]; exact h.productOffset
  · rw [he _ (by decide)]; exact h.productMask
  · rw [he _ (by decide)]; exact h.selectorWidth
  · rw [he _ (by decide)]; exact h.selectorRepeat
  · rw [he _ (by decide)]; exact h.selectorGuard
  · rw [he _ (by decide)]; exact h.selectorWeights
  · rw [he _ (by decide)]; exact h.ret

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- The reordering multiplier of one selected bit. Its exponent is
the distance from its packed position to the extraction position. -/
def reorderFactor (b offset : ℕ) (shift : ℕ → ℕ) (p : ℕ) : ℕ :=
  2 ^ (offset - (p % b + shift (p / b)))

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

def reorderFields (L : ProjectionLayout) : List ℕ :=
  L.positions.map (reorderFactor L.blockWidth L.bitOffset L.shift)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

def positionsBeforeBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (p / b < j)

def positionsInBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (p / b = j)

def positionsAfterBlock (b j : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter fun p => decide (j < p / b)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Packed raw significant positions, in increasing order. This supports
both the new column rank and the endpoints of a changed projection block. -/
structure PositionRankReady {w : ℕ} (m : Mem w) (positions : List ℕ) (r : ℕ) : Prop where
  positionsWord : m.regs 70 = .word (BitVec.ofNat w (pack r positions))
  repeatWord : m.regs 71 = .word (BitVec.ofNat w (ones r positions.length))
  guardWord : m.regs 72 = .word (BitVec.ofNat w (guards r positions.length))
  fieldWidth : m.regs 73 = .word (BitVec.ofNat w r)
  ret : m.regs 68 ≠ .word 0

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

def readHeaderCells {w : ℕ} (m : Mem w) (block : Block w) (dst source : ℕ) : ℕ → Mem w
  | 0 => m
  | n + 1 =>
    readHeaderCells ((m.setReg 9 (.word (BitVec.ofNat w source))).setReg dst (block.data source))
      block (dst + 1) (source + 1) n

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def afterSlottedHeader {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := ((m.setReg 29 (m.regs 27)).setReg 30 (.word 1)).setReg 31 (.word 1)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 18))).setReg 33 (head.data 18)
  (b.setReg 7 (.word (BitVec.ofNat w 19))).setReg 34 (head.data 19)

attribute [local irreducible] run readHeaderCells

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def headerCellHeap {w : ℕ} (head : Block w) (i : ℕ) (v : Val w) : Block w :=
  { head with data := Function.update head.data i v }

attribute [local irreducible] run

/-- The basic header writeback preserves capacity, ownership and all
additional header cells. -/
structure HeaderTailFrame {w : ℕ} (before after : Block w) : Prop where
  size : after.size = before.size
  owner : after.callerOwned = before.callerOwned
  data : ∀ i, 20 ≤ i → after.data i = before.data i

/-- The staged values are the precise fields required by the ordinary
heap-node lookup and rank entry points. -/
structure SlottedHeaderStaging {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys slots : List ℕ) (keyAddr r s : ℕ) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  rows : WordBundle m 51 (fixedMatchWords keys L.positions r)
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)
  keysPtr : m.regs 57 = .ptr keyAddr
  slotWord : m.regs 58 = .word (BitVec.ofNat w (pack s slots))
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def fillKeySlot {w : ℕ} (B : Block w) (slot key : ℕ) : Block w :=
  { B with data := Function.update B.data slot (.word (BitVec.ofNat w key)) }

private def updateKeyBlock {w : ℕ} (m : Mem w) (addr : ℕ) (B : Block w) (slot key : ℕ) : Mem w :=
  { m with heap := Function.update m.heap addr (some (fillKeySlot B slot key)) }

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

def afterLoadPreparedSlotInsertion {w : ℕ} (m : Mem w) : Mem w :=
  let a := (m.setReg 51 (m.regs 1)).setReg 52 (m.regs 0)
  let b := ((a.setReg 10 (m.regs 57)).setReg 11 (m.regs 61)).setReg 12 (.word 1)
  (((b.setReg 0 (m.regs 64)).setReg 1 (m.regs 63)).setReg 2 (m.regs 59)).setReg 3 (m.regs 62)

def afterInsertionStaging {w : ℕ} (m : Mem w) (r n : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := ((m.setReg 58 (m.regs 0)).setReg 8 (m.regs 60)).setReg 55 (m.regs 66)
  let b := ((a.setReg 4 (.word 1)).setReg 5 (.word (W (r * n)))).setReg 5 (.word (W (2 ^ (r * n))))
  let c := (b.setReg 53 (.word (W (ones r (n + 1))))).setReg 6 (.word (W (r - 1)))
  c.setReg 54 (.word (W (guards r (n + 1))))

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie Classical

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields Classical

attribute [local irreducible] run

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

theorem RowInsertionReady.copy {w : ℕ} {m n : Mem w} {a : RowInsertionArgs}
    (h : RowInsertionReady m a) (he : ∀ i, 13 ≤ i → n.regs i = m.regs i) :
    RowInsertionReady n a := by
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [he _ (by omega)]
    exact h.words j hj
  · rw [he _ (by decide)]
    exact h.ret

attribute [local irreducible] run

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

open FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

open FusionTrie

structure RowRuntimeInputs {w : ℕ} (m : Mem w) (keys oldCols newCols : List ℕ)
    (query first r s col witness rank : ℕ) : Prop where
  rows : WordBundle m 21 (fixedMatchWords keys oldCols r)
  matchedIndex : m.regs 38 = .word (BitVec.ofNat w witness)
  insertIndex : m.regs 39 = .word (BitVec.ofNat w rank)
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)
  column : m.regs 77 = .word (BitVec.ofNat w col)
  projectedWitness : m.regs 80 = .word (BitVec.ofNat w (project newCols first.testBit))
  newDirection : m.regs 81 = .word (BitVec.ofNat w
    (if query.testBit (branchBit query first) then 1 else 0))
  oldDirection : m.regs 82 = .word (BitVec.ofNat w
    (if first.testBit (branchBit query first) then 1 else 0))
  ret : m.regs 32 ≠ .word 0

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem NodeInsertReady.copy {w : ℕ} {m a : Mem w} {L : ProjectionLayout}
    {addr keyAddr query slot r s count offset slotWord : ℕ}
    (h : NodeInsertReady m L addr keyAddr query slot r s count offset slotWord)
    (he : ∀ j, 40 ≤ j → a.regs j = m.regs j) :
    NodeInsertReady a L addr keyAddr query slot r s count offset slotWord := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [he _ (by omega)]; exact h.first i hi
  · intro i hi; rw [he _ (by omega)]; exact h.second i hi
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.keyPtr
  · rw [he _ (by decide)]; exact h.slotWidth
  · rw [he _ (by decide)]; exact h.headPtr
  · rw [he _ (by decide)]; exact h.key
  · rw [he _ (by decide)]; exact h.slotIndex
  · rw [he _ (by decide)]; exact h.splitOffset
  · rw [he _ (by decide)]; exact h.oldSlots
  · rw [he _ (by decide)]; exact h.rowCount
  · rw [he _ (by decide)]; exact h.rowWidth
  · rw [he _ (by decide)]; exact h.rowRepeat
  · rw [he _ (by decide)]; exact h.ret

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

def releaseFusionSlot : Program :=
  [.const 2 1, .bin .shl 2 2 1, .bin .or 0 0 2, .halt]

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

open FusionFields

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

theorem ProjectionLayout.Complete.fresh {L : ProjectionLayout} (h : L.Complete) {p : ℕ}
    (hp : L.mask.testBit p = false) : p ∉ L.positions := fun hm => by
  have he := (h.bits p).mp hm
  rw [hp] at he
  contradiction

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

/-- Inputs immediately after insertion nomination. The original projection
descriptor is still in place, and the chosen matched key is in register 37. -/
structure ExistingPlacementReady {w : ℕ} (m : Mem w) (L : ProjectionLayout)
    (keys : List ℕ) (query first rowWidth slotWidth posWidth witness rank mask : ℕ) : Prop where
  projection : ProjectionReady (m.setReg 28 (.word (BitVec.ofNat w first))) L first
  positions : PositionRankReady m L.positions posWidth
  rows : WordBundle m 21 (fixedMatchWords keys L.positions rowWidth)
  ret : m.regs 32 ≠ .word 0
  slotWidthWord : m.regs 59 = .word (BitVec.ofNat w slotWidth)
  firstKey : m.regs 37 = .word (BitVec.ofNat w first)
  witnessIndex : m.regs 38 = .word (BitVec.ofNat w witness)
  insertionRank : m.regs 39 = .word (BitVec.ofNat w rank)
  pivot : m.regs 35 = .word (BitVec.ofNat w (branchBit query first))
  newDirection : m.regs 5 = .word (BitVec.ofNat w
    (if query.testBit (branchBit query first) then 1 else 0))
  oldDirection : m.regs 6 = .word (BitVec.ofNat w
    (if first.testBit (branchBit query first) then 1 else 0))
  freeMask : m.regs 69 = .word (BitVec.ofNat w mask)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Header fields that remain fixed in the branch where insertion reuses
an existing significant column. The pointer and the old slot word are
also saved for the later writeback. -/
structure CapturedInsertHeader {w : ℕ} (m : Mem w) (L : ProjectionLayout) (slots : List ℕ)
    (addr keyAddr query s : ℕ) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)
  keyPointer : m.regs 57 = .ptr keyAddr
  slotWidth : m.regs 59 = .word (BitVec.ofNat w s)
  nodePointer : m.regs 60 = .ptr addr
  key : m.regs 61 = .word (BitVec.ofNat w query)
  slotsWord : m.regs 64 = .word (BitVec.ofNat w (pack s slots))
  rowReturn : m.regs 32 ≠ .word 0
  outerReturn : m.regs 68 ≠ .word 0

private def capturedInsertHeaderMem {w : ℕ} (m : Mem w) (L : ProjectionLayout) (slots : List ℕ)
    (addr keyAddr query s : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := m.putWords 40 (L.firstWords ++ L.secondWords)
  let b := (((a.setReg 56 (.word (W L.mask))).setReg 57 (.ptr keyAddr)).setReg 59 (.word (W s))).setReg 60 (.ptr addr)
  let c := (b.setReg 61 (.word (W query))).setReg 64 (.word (W (pack s slots)))
  (c.setReg 32 (.word 1)).setReg 68 (.word 1)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def loadedNominationWrites : List ℕ := List.range 10 ++ [27, 28, 35, 36, 37, 38, 39]

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def placementWrites : List ℕ := List.range 10 ++ [28, 62, 69, 77, 80, 81, 82]
private def rowRuntimeWrites : List ℕ := [7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 63, 65, 66, 67]

def insertExistingTail : Program := linkSequence 83 0 insertExistingTailStages ++ [.halt]

private theorem CapturedInsertHeader.copy {w : ℕ} {m b : Mem w} {L : ProjectionLayout}
    {slots : List ℕ} {addr keyAddr query s : ℕ}
    (h : CapturedInsertHeader m L slots addr keyAddr query s)
    (he : ∀ j, j = 32 ∨ j = 68 ∨ (40 ≤ j ∧ j ≤ 61) ∨ j = 64 → b.regs j = m.regs j) :
    CapturedInsertHeader b L slots addr keyAddr query s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h5 : i < 5 := by simpa [ProjectionLayout.firstWords] using hi
    rw [he _ (by omega)]; exact h.first i hi
  · intro i hi
    have h6 : i < 6 := by simpa [ProjectionLayout.secondWords] using hi
    rw [he _ (by omega)]; exact h.second i hi
  · rw [he _ (by decide)]; exact h.mask
  · rw [he _ (by decide)]; exact h.keyPointer
  · rw [he _ (by decide)]; exact h.slotWidth
  · rw [he _ (by decide)]; exact h.nodePointer
  · rw [he _ (by decide)]; exact h.key
  · rw [he _ (by decide)]; exact h.slotsWord
  · rw [he _ (by decide)]; exact h.rowReturn
  · rw [he _ (by decide)]; exact h.outerReturn

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def loadedInsertionHeader {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := (m.setReg 7 (.word (BitVec.ofNat w 20))).setReg 69 (head.data 20)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 21))).setReg 70 (head.data 21)
  let c := (b.setReg 7 (.word (BitVec.ofNat w 22))).setReg 71 (head.data 22)
  let d := (c.setReg 7 (.word (BitVec.ofNat w 23))).setReg 72 (head.data 23)
  let e := (d.setReg 7 (.word (BitVec.ofNat w 24))).setReg 73 (head.data 24)
  e.setReg 83 (.word 1)

attribute [local irreducible] run

private def afterFreeMaskStore {w : ℕ} (m : Mem w) (head : Block w) (addr : ℕ) : Mem w :=
  { m.setReg 7 (.word (BitVec.ofNat w 20)) with
    heap := Function.update m.heap addr
      (some { head with data := Function.update head.data 20 (m.regs 69) }) }

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem SlottedHeapNode.copy {w : ℕ} {m a : Mem w} {addr keyAddr : ℕ}
    {L : ProjectionLayout} {keys slots : List ℕ} {r s : ℕ} {head : Block w}
    (h : SlottedHeapNode m addr keyAddr L keys slots r s head) (he : a.heap = m.heap) :
    SlottedHeapNode a addr keyAddr L keys slots r s head :=
  ⟨(congrFun he addr).trans h.header, h.headerSize, h.firstWords, h.secondWords,
    h.matchingWords, h.mask, h.pointer, h.slotWord, h.slotWidth, h.keyBlock.copy he⟩

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private theorem PositionRankReady.copy {w : ℕ} {m a : Mem w} {positions : List ℕ} {r : ℕ}
    (h : PositionRankReady m positions r)
    (he : ∀ i, i = 68 ∨ (70 ≤ i ∧ i ≤ 73) → a.regs i = m.regs i) :
    PositionRankReady a positions r := by
  constructor
  · rw [he _ (by decide)]; exact h.positionsWord
  · rw [he _ (by decide)]; exact h.repeatWord
  · rw [he _ (by decide)]; exact h.guardWord
  · rw [he _ (by decide)]; exact h.fieldWidth
  · rw [he _ (by decide)]; exact h.ret

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

structure RepairFactorBandReady {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p s : ℕ) : Prop where
  factors : m.regs 0 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  oldShift : m.regs 90 = .word (BitVec.ofNat w (L.shift (p / L.blockWidth)))
  newShift : m.regs 19 = .word (BitVec.ofNat w s)
  fieldWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  lowerRank : m.regs 78 =
    .word (BitVec.ofNat w (positionsBeforeBlock L.blockWidth (p / L.blockWidth) L.positions).length)
  bandCount : m.regs 79 =
    .word (BitVec.ofNat w (positionsInBlock L.blockWidth (p / L.blockWidth) L.positions).length)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

structure NewProjectionFactorReady {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p : ℕ) : Prop where
  oldFactors : m.regs 0 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  rawBit : m.regs 35 = .word (BitVec.ofNat w p)
  chosenShift : m.regs 19 = .word (BitVec.ofNat w (L.shift (p / L.blockWidth)))
  columnRank : m.regs 77 = .word (BitVec.ofNat w (L.positions.filter fun a => decide (a < p)).length)
  blockWidth : m.regs 86 = .word (BitVec.ofNat w L.blockWidth)
  factorOffset : m.regs 87 = .word (BitVec.ofNat w L.bitOffset)
  fieldWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  ret : m.regs 89 ≠ .word 0

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

structure NovelFactorInputs {w : ℕ} (m : Mem w) (L : ProjectionLayout) (p width k posWidth : ℕ) : Prop where
  repair : ProjectionRepairReady m L p width (k ^ 2 / 2)
  positions : PositionRankReady m L.positions posWidth
  bit : m.regs 35 = .word (BitVec.ofNat w p)
  oldFactors : m.regs 45 = .word (BitVec.ofNat w (pack L.flagsWidth (reorderFields L)))
  blockWidth : m.regs 86 = .word (BitVec.ofNat w L.blockWidth)
  bitOffset : m.regs 87 = .word (BitVec.ofNat w L.bitOffset)
  factorWidth : m.regs 88 = .word (BitVec.ofNat w L.flagsWidth)
  factorReturn : m.regs 89 ≠ .word 0
  ret : m.regs 91 ≠ .word 0

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open scoped BigOperators

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Projection fields in the registers used to write a node header. -/
structure StagedProjectionHeader {w : ℕ} (m : Mem w) (L : ProjectionLayout) : Prop where
  first : WordBundle m 40 L.firstWords
  second : WordBundle m 45 L.secondWords
  mask : m.regs 56 = .word (BitVec.ofNat w L.mask)

private def factorWordWrites : List ℕ := List.range 20 ++ [40, 45, 56, 74, 75, 76, 77, 78, 79, 90]
private def positionTableWrites : List ℕ := List.range 10 ++ [70, 71, 72, 92]

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def stagedProjectionMem {w : ℕ} (m : Mem w) (L : ProjectionLayout) (key : ℕ) : Mem w :=
  let a := m.putWords 10 (L.firstWords ++ L.secondWords)
  ((a.setReg 26 (.word (BitVec.ofNat w L.mask))).setReg 28 (.word (BitVec.ofNat w key))).setReg 30 (.word 1)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Count-dependent selector constants for the fixed node capacity.
They are reused on each repair while the capacity stays fixed. -/
structure ProjectionSelectorWords {w : ℕ} (m : Mem w) (width count : ℕ) : Prop where
  widthWord : m.regs 95 = .word (BitVec.ofNat w width)
  repeatWord : m.regs 96 = .word (BitVec.ofNat w (ones width count))
  guardWord : m.regs 97 = .word (BitVec.ofNat w (guards width count))
  weights : m.regs 98 = .word (BitVec.ofNat w (shiftWeights width count))

private noncomputable def afterPrepareNovelDescriptor {w : ℕ} (m : Mem w) (L : ProjectionLayout) (keys : List ℕ)
    (rowWidth p width n : ℕ) : Mem w :=
  let W := BitVec.ofNat w
  let a := m.putWords 100 (fixedMatchWords keys L.positions rowWidth)
  let b := (((a.setReg 81 (m.regs 5)).setReg 82 (m.regs 6)).setReg 86 (.word (W L.blockWidth))).setReg
    87 (.word (W L.bitOffset))
  let c := b.putWords 20 [L.mask, projectionShiftWord L, L.blockWidth]
  let d := ((((c.setReg 1 (.word 2)).setReg 2 (.word (W (2 * L.blockWidth)))).setReg
    23 (.word (W (L.pairs - 1)))).setReg 3 (.word 1)).setReg 23 (.word (W L.pairs))
  let e := d.putWords 24 [p, evenBlockMask L.blockWidth L.pairs, 2 * L.blockWidth * (L.pairs - 1),
    2 ^ (2 * L.blockWidth) - 1, width, ones width n, guards width n, shiftWeights width n]
  (((e.setReg 89 (.word 1)).setReg 91 (.word 1)).setReg 93 (.word 1)).setReg 33 (.word 1)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def prepWrites : List ℕ :=
  [1, 2, 3, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33,
   81, 82, 86, 87, 89, 91, 93, 100, 101, 102, 103, 104]

private def repairWrites : List ℕ :=
  List.range 20 ++ [40, 45, 47, 48, 49, 50, 56, 70, 71, 72, 74, 75, 76, 77, 78, 79, 90, 92]

private def projectWrites : List ℕ := List.range 21 ++ [26, 28, 30, 80]

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def updatedInsertionHeader {w : ℕ} (m : Mem w) (head : Block w) : Block w :=
  { head with data := Function.update (Function.update (Function.update
    (Function.update (Function.update head.data 20 (m.regs 69)) 21 (m.regs 70))
    22 (m.regs 71)) 23 (m.regs 72)) 24 (m.regs 73) }

private def afterInsertionHeaderStore {w : ℕ} (m : Mem w) (head : Block w) (addr : ℕ) : Mem w :=
  { m.setReg 7 (.word (BitVec.ofNat w 24)) with
    heap := Function.update m.heap addr (some (updatedInsertionHeader m head)) }

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def novelRowRuntimeWrites : List ℕ := [7, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 63, 65, 66, 67]

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem ProjectionSelectorHeader.copy {w : ℕ} {head B : Block w} {flagsWidth width count : ℕ}
    (h : ProjectionSelectorHeader head flagsWidth width count) (hsize : B.size = head.size)
    (hdata : ∀ i, 25 ≤ i → B.data i = head.data i) : ProjectionSelectorHeader B flagsWidth width count :=
  ⟨hsize.symm ▸ h.size, (hdata 25 (by decide)).trans h.flags, (hdata 26 (by decide)).trans h.widthWord,
    (hdata 27 (by decide)).trans h.repeatWord, (hdata 28 (by decide)).trans h.guardWord,
    (hdata 29 (by decide)).trans h.weights⟩

private def loadedProjectionSelectors {w : ℕ} (m : Mem w) (head : Block w) : Mem w :=
  let a := (m.setReg 7 (.word (BitVec.ofNat w 25))).setReg 88 (head.data 25)
  let b := (a.setReg 7 (.word (BitVec.ofNat w 26))).setReg 95 (head.data 26)
  let c := (b.setReg 7 (.word (BitVec.ofNat w 27))).setReg 96 (head.data 27)
  let d := (c.setReg 7 (.word (BitVec.ofNat w 28))).setReg 97 (head.data 28)
  (d.setReg 7 (.word (BitVec.ofNat w 29))).setReg 98 (head.data 29)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement

end DynStrings.Supplement

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def singletonStaging {w : ℕ} (m : Mem w) : Mem w :=
  (((((m.setReg 62 (m.regs 1)).setReg 69 (m.regs 0)).setReg 63 (.word 0)).setReg 65
    (.word 0)).setReg 66 (m.regs 25)).setReg 67 (.word 0)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionTrie

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionTrie

theorem mem_liveColumns {keys : Finset ℕ} {bit : ℕ} :
    bit ∈ liveColumns keys ↔ ∃ key ∈ keys, Cares keys key bit := by
  classical
  unfold liveColumns
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Cares]
  constructor
  · rintro ⟨k, hk, other, ⟨hne, hOther⟩, hbit⟩
    exact ⟨k, hk, other, hOther, hne, hbit⟩
  · rintro ⟨k, hk, other, hOther, hne, hbit⟩
    exact ⟨k, hk, other, ⟨hne, hOther⟩, hbit⟩

/-- There is at most one newly used bit when adding a fresh key. -/
theorem liveColumns_insert_subset {keys : Finset ℕ} {query first : ℕ}
    (hmatch : Matches keys query first) (hfresh : query ∉ keys) :
    liveColumns (insert query keys) ⊆ insert (branchBit query first) (liveColumns keys) := by
  classical
  intro bit hb
  obtain ⟨key, hk, hCare⟩ := mem_liveColumns.mp hb
  rw [Finset.mem_insert]
  rcases Finset.mem_insert.mp hk with rfl | hk
  · rcases (cares_insert_new hmatch hfresh).mp hCare with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_liveColumns.mpr ⟨first, hmatch.1, h⟩)
  · rcases (cares_insert_existing hmatch hfresh hk).mp hCare with h | ⟨h, _⟩
    · exact Or.inr (mem_liveColumns.mpr ⟨key, hk, h⟩)
    · exact Or.inl h

/-- At most one fewer live columns than keys are needed. This supplies
the significant-mask capacity bound for a node without unused columns. -/
theorem liveColumns_card_le (keys : Finset ℕ) : (liveColumns keys).card ≤ keys.card - 1 := by
  classical
  induction keys using Finset.induction_on with
  | empty => simp [liveColumns]
  | @insert query keys hfresh ih =>
    by_cases hkeys : keys.Nonempty
    · obtain ⟨first, hmatch⟩ := exists_match keys hkeys query
      have hNew := Finset.card_le_card (liveColumns_insert_subset hmatch hfresh)
      have hBound := (Finset.card_insert_le (a := branchBit query first) (s := liveColumns keys))
      have hPos : 0 < keys.card := Finset.card_pos.mpr hkeys
      rw [Finset.card_insert_of_notMem hfresh]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hkeys]
      simp [liveColumns]

end DynStrings.Supplement.FusionTrie

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Complete layouts and exact masks recover the coverage invariant
for the packed row representation. -/
theorem ExactColumnMask.covers {L : ProjectionLayout} {keys : Finset ℕ}
    (hMask : ExactColumnMask L keys) (hComplete : L.Complete) : Covers keys L.positions := by
  intro key hk bit hCare
  apply (hComplete.bits bit).mpr
  apply mem_bitSupport.mp
  rw [show bitSupport L.mask = liveColumns keys from hMask]
  exact mem_liveColumns.mpr ⟨key, hk, hCare⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Remove an unused significant position without moving any retained
block or changing any shift parameter. -/
def ProjectionLayout.dropPosition (L : ProjectionLayout) (p : ℕ) : ProjectionLayout :=
  { L with mask := L.mask ^^^ 2 ^ p, positions := L.positions.erase p }

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Inserting a row may change the projection mask, positions, and shifts,
while the capacity-specific parameters stay fixed. -/
structure ProjectionLayout.SameGeometry (R L : ProjectionLayout) : Prop where
  blockWidth : R.blockWidth = L.blockWidth
  pairs : R.pairs = L.pairs
  maxShift : R.maxShift = L.maxShift
  flagsWidth : R.flagsWidth = L.flagsWidth
  bitOffset : R.bitOffset = L.bitOffset

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem SlottedPayloadBlock.copy {w : ℕ} {m n : Mem w} {addr : ℕ} {slots : List ℕ} {payloads : List (Val w)}
    (h : SlottedPayloadBlock m addr slots payloads) (he : n.heap = m.heap) :
    SlottedPayloadBlock n addr slots payloads :=
  ⟨he.symm ▸ h.contents⟩

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Empty projection metadata uses no significant positions and no block shifts. -/
def ProjectionLayout.empty (b p shiftLimit : ℕ) : ProjectionLayout :=
  { blockWidth := b
    pairs := p
    mask := 0
    shift := fun _ => 0
    maxShift := shiftLimit
    flagsWidth := 2 * (b + shiftLimit) + 1
    bitOffset := b + shiftLimit
    positions := [] }

/-- The finite mask and the sorted column list have the same cardinality.
This transfers the compressed trie's bound to every packed word. -/
theorem ExactColumnMask.positions_length_le {L : ProjectionLayout} {keys : Finset ℕ}
    (he : ExactColumnMask L keys) (hc : L.Complete) :
    L.positions.length ≤ keys.card - 1 := by
  have hset : L.positions.toFinset = bitSupport L.mask := by
    ext i
    rw [List.mem_toFinset, hc.bits, mem_bitSupport]
  rw [← List.toFinset_card_of_nodup (hc.sorted.imp fun h => h.ne), hset, he]
  exact liveColumns_card_le keys

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

private def preparedPayloadRead {w : ℕ} (m : Mem w) (head : Block w) (i : ℕ) : Mem w :=
  let a := ((m.setReg 4 (.word 1)).setReg 10 (m.regs 0)).setReg 0 (.word (BitVec.ofNat w i))
  let b := (a.setReg 7 (.word (BitVec.ofNat w 18))).setReg 1 (head.data 18)
  ((b.setReg 7 (.word (BitVec.ofNat w 19))).setReg 2 (head.data 19)).setReg 3 (m.regs 89)

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionSearchNode.aligned {w : ℕ} {m : Mem w} {addr dataAddr : ℕ} {keys : List ℕ}
    {payloads : List (Val w)} (h : FusionSearchNode m addr dataAddr keys payloads) :
    payloads.length = keys.length := by
  obtain ⟨_, _, _, hRows⟩ := h.payloadBlock.contents
  exact hRows.length_eq.symm.trans h.node.keyBlock.length_eq

def FusionSearchNode.copy {w : ℕ} {m a : Mem w} {addr dataAddr : ℕ} {keys : List ℕ}
    {payloads : List (Val w)} (h : FusionSearchNode m addr dataAddr keys payloads) (he : a.heap = m.heap) :
    FusionSearchNode a addr dataAddr keys payloads where
  layout := h.layout
  head := h.head
  slots := h.slots
  keyAddr := h.keyAddr
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  valid := h.valid
  node := ⟨(congrFun he addr).trans h.node.header, h.node.headerSize, h.node.firstWords,
    h.node.secondWords, h.node.matchingWords, h.node.mask, h.node.pointer, h.node.slotWord,
    h.node.slotWidth, h.node.keyBlock.copy he⟩
  payloadBlock := h.payloadBlock.copy he
  sorted := h.sorted
  covers := h.covers
  columnsFit := h.columnsFit
  rowWidthFit := h.rowWidthFit
  rowsFit := h.rowsFit
  slotWidthPositive := h.slotWidthPositive
  slotsFit := h.slotsFit
  slotBound := h.slotBound

private theorem rank_mono (keys : Finset ℕ) {x y : ℕ} (h : x ≤ y) : keyRank keys x ≤ keyRank keys y := by
  apply Finset.card_le_card
  intro k hk
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.trans_le h⟩

theorem rank_fence_iff (keys : List ℕ) (hs : keys.Pairwise (· < ·)) (x j : ℕ) (hj : j < keys.length) :
    j < keyRank keys.toFinset x ↔ keys[j] < x := by
  have hRank := strict_rank_at_row keys hs j hj
  constructor
  · intro hlt
    by_contra! hGe
    exact (Nat.not_lt_of_ge (hRank ▸ rank_mono keys.toFinset hGe)) hlt
  · intro hlt
    rw [← hRank]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro k hk
      obtain ⟨hk, hlt'⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk, hlt'.trans hlt⟩
    · intro he
      have hm : keys[j] ∈ keys.toFinset.filter (· < x) :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hj), hlt⟩
      rw [← he] at hm
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hm).2

theorem rank_below_fence {keys : List ℕ} (hs : keys.Pairwise (· < ·)) {x upper : ℕ}
    (hu : upper ∈ keys) (hx : x ≤ upper) : keyRank keys.toFinset x < keys.length := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hu
  apply LT.lt.trans_le' hj
  rw [← strict_rank_at_row keys hs j hj]
  exact rank_mono _ (he ▸ hx)

theorem rank_fence_contains {keys : List ℕ} (hs : keys.Pairwise (· < ·)) {x : ℕ}
    (hi : keyRank keys.toFinset x < keys.length) : x ≤ keys[keyRank keys.toFinset x] :=
  Nat.le_of_not_gt (fun h => Nat.lt_irrefl _ ((rank_fence_iff keys hs x _ hi).mpr h))

attribute [local irreducible] run

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionTreeDescriptor.copy {w : ℕ} {m a : Mem w} {entry head payload : ℕ} {internal : Bool}
    (h : FusionTreeDescriptor m entry head payload internal) (he : a.heap = m.heap) :
    FusionTreeDescriptor a entry head payload internal := by
  refine ⟨?_⟩
  rw [he]
  exact h.cells

theorem FusionTreeRep.copy {w : ℕ} {m a : Mem w} {minDegree entry height upper : ℕ}
    {rows : List (ℕ × Val w)} (h : FusionTreeRep m minDegree entry height upper rows) (he : a.heap = m.heap) :
    FusionTreeRep a minDegree entry height upper rows := by
  induction h with
  | leaf desc node upperBound => exact .leaf (desc.copy he) (node.copy he) upperBound
  | branch desc node lastFence aligned enoughChildren nonempty ranges subtrees ih =>
    exact .branch (desc.copy he) (node.copy he) lastFence aligned enoughChildren nonempty ranges ih

/-- For a query in the node's range, an entry can occur in the selected
child exactly when it occurs in the branch's logical entries. -/
theorem rank_partitions_lookup {w : ℕ} (fences : List ℕ) (children : List (ℕ × List (ℕ × Val w)))
    (hs : fences.Pairwise (· < ·)) (aligned : children.length = fences.length)
    (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
      item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
    (x : ℕ) (value : Val w) (hi : keyRank fences.toFinset x < children.length) :
    (x, value) ∈ children[keyRank fences.toFinset x].2 ↔ (x, value) ∈ children.flatMap Prod.snd := by
  let i := keyRank fences.toFinset x
  constructor
  · intro hx
    exact List.mem_flatMap.mpr ⟨children[i], List.getElem_mem hi, hx⟩
  · intro hx
    obtain ⟨ch, hCh, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hCh
    have hx' : (x, value) ∈ children[j].2 := he.symm ▸ hx
    obtain ⟨hup, hlo⟩ := ranges j hj (x, value) hx'
    have hji : ¬j < i := by
      intro hc
      exact Nat.not_lt_of_ge hup ((rank_fence_iff fences hs x j (aligned ▸ hj)).mp hc)
    have hij : ¬i < j := by
      intro hc
      exact Nat.not_lt_of_ge (rank_fence_contains hs (aligned ▸ hi)) (hlo i hc)
    have heq : j = i := by omega
    subst j
    exact hx'

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem FusionTreeDescriptor.copyAt {w : ℕ} {m n : Mem w} {entry addr dataAddr : ℕ} {tag : Bool}
    (h : FusionTreeDescriptor m entry addr dataAddr tag) (he : n.heap entry = m.heap entry) :
    FusionTreeDescriptor n entry addr dataAddr tag := by
  refine ⟨?_⟩
  rw [he]
  exact h.cells

def FusionSearchNode.copyAt {w : ℕ} {m n : Mem w} {addr dataAddr : ℕ} {keys : List ℕ} {values : List (Val w)}
    (h : FusionSearchNode m addr dataAddr keys values) (hhead : n.heap addr = m.heap addr)
    (hkeys : n.heap h.keyAddr = m.heap h.keyAddr) (hdata : n.heap dataAddr = m.heap dataAddr) :
    FusionSearchNode n addr dataAddr keys values where
  layout := h.layout
  head := h.head
  slots := h.slots
  keyAddr := h.keyAddr
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  valid := h.valid
  node := by
    refine ⟨hhead.trans h.node.header, h.node.headerSize, h.node.firstWords, h.node.secondWords,
      h.node.matchingWords, h.node.mask, h.node.pointer, h.node.slotWord, h.node.slotWidth, ?_⟩
    refine ⟨?_, h.node.keyBlock.distinct, h.node.keyBlock.wordFit⟩
    rw [hkeys]
    exact h.node.keyBlock.contents
  payloadBlock := by
    refine ⟨?_⟩
    rw [hdata]
    exact h.payloadBlock.contents
  sorted := h.sorted
  covers := h.covers
  columnsFit := h.columnsFit
  rowWidthFit := h.rowWidthFit
  rowsFit := h.rowsFit
  slotWidthPositive := h.slotWidthPositive
  slotsFit := h.slotsFit
  slotBound := h.slotBound

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private theorem routed_entry_index {w : ℕ} (fences : List ℕ) (children : List (ℕ × List (ℕ × Val w)))
    (hs : fences.Pairwise (· < ·)) (aligned : children.length = fences.length)
    (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
      item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
    {x j : ℕ} (hit : keyRank fences.toFinset x < children.length) (hj : j < children.length)
    {value : Val w} (h : (x, value) ∈ children[j].2) :
    j = keyRank fences.toFinset x := by
  obtain ⟨hUp, hLow⟩ := ranges j hj (x, value) h
  have hA : ¬j < keyRank fences.toFinset x := fun hjlt =>
    Nat.not_lt_of_ge hUp ((rank_fence_iff fences hs x j (aligned ▸ hj)).mp hjlt)
  have hB : ¬keyRank fences.toFinset x < j := fun hjgt =>
    Nat.not_lt_of_ge (rank_fence_contains hs (aligned ▸ hit)) (hLow _ hjgt)
  omega

theorem set_child_fst {α β : Type*} (xs : List (α × β)) (i : ℕ) (hi : i < xs.length) (value : β) :
    (xs.set i (xs[i].1, value)).map Prod.fst = xs.map Prod.fst := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    by_cases he : j = i
    · subst j
      simp
    · simp [List.getElem_set_ne, he, Ne.symm he]

theorem edit_preserves_entries {w : ℕ} (fences : List ℕ)
    (children : List (ℕ × List (ℕ × Val w))) (next : List (ℕ × Val w))
    (hs : fences.Pairwise (· < ·)) (aligned : children.length = fences.length)
    (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
      item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
    (x : ℕ) (replacement : Val w → Prop)
    (hit : keyRank fences.toFinset x < children.length)
    (hEdit : ∀ item, item ∈ next ↔
      if item.1 = x then replacement item.2 else item ∈ children[keyRank fences.toFinset x].2) :
    let i := keyRank fences.toFinset x
    let changed := children.set i (children[i].1, next)
    ∀ item, item ∈ changed.flatMap Prod.snd ↔
      if item.1 = x then replacement item.2 else item ∈ children.flatMap Prod.snd := by
  intro i changed item
  have hLen : changed.length = children.length := by simp [changed]
  have atHit : ∀ (hi : i < changed.length), changed[i].2 = next := by
    intro hi
    simp [changed, hit]
  have atOther (j : ℕ) (hj : j < changed.length) (hne : j ≠ i) :
      changed[j].2 = (children[j]'(hLen ▸ hj)).2 := by
    simp [changed, List.getElem_set_ne, hne, Ne.symm hne]
  by_cases he : item.1 = x
  · simp only [if_pos he]
    constructor
    · intro hm
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hj' : j = i
      · subst j
        rw [atHit] at hm
        simpa only [if_pos he] using (hEdit item).mp hm
      · rw [atOther j hj hj'] at hm
        have hPair : item = (x, item.2) := by cases item; simp_all
        have hEq := routed_entry_index fences children hs aligned ranges hit (hLen ▸ hj) (hPair ▸ hm)
        exact (hj' hEq).elim
    · intro hv
      have hm : item ∈ next := (hEdit item).mpr (by simpa only [if_pos he] using hv)
      have hi : i < changed.length := by simpa only [hLen] using hit
      exact List.mem_flatMap.mpr ⟨changed[i], List.getElem_mem hi, (atHit hi).symm ▸ hm⟩
  · simp only [if_neg he]
    constructor
    · intro hm
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hj' : j = i
      · subst j
        rw [atHit] at hm
        exact List.mem_flatMap.mpr ⟨children[i], List.getElem_mem hit, by
          simpa only [if_neg he] using (hEdit item).mp hm⟩
      · exact List.mem_flatMap.mpr ⟨children[j]'(hLen ▸ hj), List.getElem_mem (hLen ▸ hj),
          atOther j hj hj' ▸ hm⟩
    · intro hm
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hj' : j < changed.length := by simpa only [hLen] using hj
      refine List.mem_flatMap.mpr ⟨changed[j], List.getElem_mem hj', ?_⟩
      by_cases hj0 : j = i
      · subst j
        rw [atHit]
        exact (hEdit item).mpr (by simpa only [if_neg he] using hm)
      · exact (atOther j hj' hj0).symm ▸ hm

/-- Replace the reached leaf and rebuild the logical certificates on its
ancestors. The program need not write those ancestors when no split or
merge is required. The nonempty premise is only required below the root. -/
theorem FusionEditPath.replace {w : ℕ} {m n : Mem w} {b x : ℕ} {writes : Finset ℕ}
    {target bound entry height upper : ℕ} {leafRows rows newLeaf : List (ℕ × Val w)}
    (path : FusionEditPath m b x writes target bound leafRows entry height upper rows)
    (frame : FusionHeapFrame writes m n)
    (replacement : Val w → Prop)
    (updated : FusionTreeRep n b target 0 bound newLeaf)
    (hNonempty : 0 < height → 0 < newLeaf.length)
    (hEdit : ∀ item, item ∈ newLeaf ↔ if item.1 = x then replacement item.2 else item ∈ leafRows) :
    ∃ newRows, FusionTreeRep n b entry height upper newRows ∧
      (0 < newLeaf.length → 0 < newRows.length) ∧
      ∀ item, item ∈ newRows ↔ if item.1 = x then replacement item.2 else item ∈ rows := by
  induction path with
  | leaf old fits => exact ⟨newLeaf, updated, id, hEdit⟩
  | @branch entry addr dataAddr upper height fences children desc node lastFence aligned enough nonempty ranges
      hEntry hHead hKeyAddr hData hit siblings child ih =>
    let i := keyRank fences.toFinset x
    obtain ⟨next, hNext, hNextNonempty, hChildEdit⟩ := ih (fun _ => hNonempty (Nat.succ_pos _))
    let changed := children.set i (children[i].1, next)
    have hLen : changed.length = children.length := by simp [changed]
    have hi : i < fences.length := aligned ▸ hit
    have hLeafNonempty := hNonempty (Nat.succ_pos _)
    have hNewNonempty := hNextNonempty hLeafNonempty
    have changedHit : ∀ (hi : i < changed.length), changed[i] = (children[i].1, next) := by
      intro hi
      simp [changed, hit]
    have changedOther (j : ℕ) (hj : j < changed.length) (hne : j ≠ i) :
        changed[j] = children[j]'(hLen ▸ hj) := by
      simp [changed, List.getElem_set_ne, hne, Ne.symm hne]
    have newNode : FusionSearchNode n addr dataAddr fences (changed.map fun c => .ptr c.1) := by
      have he : (changed.map fun c => Val.ptr (w := w) c.1) = children.map fun c => Val.ptr (w := w) c.1 := by
        simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map (Val.ptr (w := w))) (set_child_fst children i hit next)
      rw [he]
      exact node.copyAt (frame _ hHead) (frame _ hKeyAddr) (frame _ hData)
    refine ⟨changed.flatMap Prod.snd,
      .branch (desc.copyAt (frame _ hEntry)) newNode lastFence (hLen.trans aligned)
        (hLen.symm ▸ enough) ?_ ?_ ?_, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst j
        rw [changedHit]
        exact hNewNonempty
      · rw [changedOther j hj hji]
        exact nonempty j (hLen ▸ hj)
    · intro j hj item hm
      by_cases hji : j = i
      · subst j
        rw [changedHit] at hm
        by_cases he : item.1 = x
        · rw [he]
          exact ⟨rank_fence_contains node.sorted hi, fun l hl =>
            (rank_fence_iff fences node.sorted x l (hl.trans hi)).mp hl⟩
        · exact ranges i hit item (by simpa only [if_neg he] using (hChildEdit item).mp hm)
      · rw [changedOther j hj hji] at hm
        exact ranges j (hLen ▸ hj) item hm
    · intro j hj
      by_cases hji : j = i
      · subst j
        simpa only [changedHit] using hNext
      · rw [changedOther j hj hji]
        obtain ⟨footprint, hDisjoint, hStable⟩ := siblings j (hLen ▸ hj) hji
        exact hStable n (fun a ha => frame a (Finset.disjoint_left.mp hDisjoint ha))
    · intro _
      have hi' : i < changed.length := hLen.symm ▸ hit
      obtain ⟨item, hm⟩ := List.exists_mem_of_ne_nil next (List.ne_nil_of_length_pos hNewNonempty)
      have hMem : item ∈ changed.flatMap Prod.snd :=
        List.mem_flatMap.mpr ⟨changed[i], List.getElem_mem hi', by simpa only [changedHit] using hm⟩
      exact List.length_pos_of_mem hMem
    · exact edit_preserves_entries fences children next node.sorted aligned ranges x replacement hit hChildEdit

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem WritableFusionLeaf.length_eq {w : ℕ} {m : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows) : h.slots.length = rows.length := by
  simpa using h.node.node.keyBlock.length_eq

theorem WritableFusionLeaf.length_le {w : ℕ} {m : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows) : rows.length ≤ h.capacity := by
  have hs : h.slots.toFinset ⊆ Finset.range h.capacity :=
    fun j hj => Finset.mem_range.mpr (h.node.free.liveFits j (List.mem_toFinset.mp hj))
  have hc := Finset.card_le_card hs
  simpa [List.toFinset_card_of_nodup h.node.node.keyBlock.distinct, h.length_eq] using hc

def WritableFusionLeaf.toSearch {w : ℕ} {m : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows) :
    FusionSearchNode m blocks.head blocks.payloads (rows.map Prod.fst) (rows.map Prod.snd) where
  layout := h.layout
  head := h.head
  slots := h.slots
  keyAddr := blocks.keys
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  valid := h.valid
  node := h.node.node
  payloadBlock := h.data
  sorted := h.sorted
  covers := h.exactMask.covers h.complete
  columnsFit := by
    have hCard : (rows.map Prod.fst).toFinset.card ≤ h.capacity :=
      (List.toFinset_card_le _).trans (by simpa using h.length_le)
    exact (h.exactMask.positions_length_le h.complete).trans_lt
      ((Nat.sub_le _ _).trans_lt (hCard.trans_lt h.budget.rowWidth))
  rowWidthFit := by
    have ht := Nat.mul_le_mul_left h.rowWidth h.positiveCapacity
    simpa only [Nat.mul_one] using ht.trans h.rowBudget
  rowsFit := by simpa using (Nat.mul_le_mul_left h.rowWidth h.length_le).trans h.rowBudget
  slotWidthPositive := h.slotWidthPositive
  slotsFit := by rw [h.length_eq]; exact (Nat.mul_le_mul_left h.slotWidth h.length_le).trans h.slotBudget
  slotBound j hj := (h.node.free.liveFits j hj).trans_le h.capacitySlot

theorem WritableFusionLeaf.toTree {w : ℕ} {m : Mem w} {entry upper b : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows) :
    FusionTreeRep m b entry 0 upper rows :=
  .leaf h.descriptor h.toSearch h.upperBound

/-- The writable certificate only reads the descriptor and its three blocks. -/
def WritableFusionLeaf.copyAt {w : ℕ} {m n : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows)
    (he : ∀ j ∈ insert entry blocks.writes, n.heap j = m.heap j) :
    WritableFusionLeaf n entry blocks upper rows where
  layout := h.layout
  head := h.head
  slots := h.slots
  rowWidth := h.rowWidth
  slotWidth := h.slotWidth
  positionWidth := h.positionWidth
  capacity := h.capacity
  bitmap := h.bitmap
  selectorWidth := h.selectorWidth
  selectorSize := h.selectorSize
  descriptor := h.descriptor.copyAt (he _ (by simp))
  entrySeparate := h.entrySeparate
  keySeparate := h.keySeparate
  dataSeparate := h.dataSeparate
  payloadKeySeparate := h.payloadKeySeparate
  node := by
    have hh := he blocks.head (by simp [FusionLeafBlocks.writes])
    have hk := he blocks.keys (by simp [FusionLeafBlocks.writes])
    have hd := he blocks.payloads (by simp [FusionLeafBlocks.writes])
    refine ⟨(h.toSearch.copyAt hh hk hd).node, h.node.aux, ?_, h.node.free⟩
    rw [hk]
    exact h.node.keyCapacity
  data := by
    refine ⟨?_⟩
    rw [he blocks.payloads (by simp [FusionLeafBlocks.writes])]
    exact h.data.contents
  payloadCapacity := by rw [he blocks.payloads (by simp [FusionLeafBlocks.writes])]; exact h.payloadCapacity
  valid := h.valid
  complete := h.complete
  exactMask := h.exactMask
  selectors := h.selectors
  budget := h.budget
  positiveCapacity := h.positiveCapacity
  slotWidthPositive := h.slotWidthPositive
  capacityWord := h.capacityWord
  capacitySlot := h.capacitySlot
  capacitySelector := h.capacitySelector
  rowBudget := h.rowBudget
  slotBudget := h.slotBudget
  sorted := h.sorted
  upperBound := h.upperBound
  span := h.span

def insertLeafRow {w : ℕ} (rows : List (ℕ × Val w)) (x : ℕ) (value : Val w) : List (ℕ × Val w) :=
  let i := keyRank (rows.map Prod.fst).toFinset x
  rows.take i ++ (x, value) :: rows.drop i

theorem mem_insertLeafRow {w : ℕ} (rows : List (ℕ × Val w)) (x : ℕ) (value : Val w)
    (item : ℕ × Val w) : item ∈ insertLeafRow rows x value ↔ item = (x, value) ∨ item ∈ rows := by
  let r := keyRank (rows.map Prod.fst).toFinset x
  have hRows : item ∈ rows.take r ∨ item ∈ rows.drop r ↔ item ∈ rows := by
    rw [← List.mem_append, List.take_append_drop]
  change item ∈ rows.take r ++ (x, value) :: rows.drop r ↔ item = (x, value) ∨ item ∈ rows
  simp only [List.mem_append, List.mem_cons]
  rw [← hRows]
  tauto

attribute [local irreducible] run

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10500000 in
/-- Insert in a leaf with room. Register 150 carries its descriptor, 151
carries the retained query, and 202 supplies the payload. The three
data blocks are the entire write footprint. -/
theorem insertFusionLeaf_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (entry upper x : ℕ) (blocks : FusionLeafBlocks) (rows : List (ℕ × Val w)) (value : Val w)
    (h : WritableFusionLeaf m entry blocks upper rows)
    (hw : 5 ≤ w) (hFits : x ≤ upper) (hFresh : x ∉ (rows.map Prod.fst).toFinset) (hRoom : rows.length < h.capacity)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 151 = .word (BitVec.ofNat w x)) (hValue : m.regs 202 = value) :
    let out := run junk insertFusionLeaf ω ⟨0, m, .running⟩ 982
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ FusionHeapFrame blocks.writes m out.mem ∧
      Nonempty (WritableFusionLeaf out.mem entry blocks upper (insertLeafRow rows x value)) := by
  simpa only [insertLeafRow] using
    DynStrings.Supplement.fusion_writable_leaf_insert_with_room junk ω m entry upper x blocks rows value h hw hFits hFresh hRoom hEntry hQuery hValue

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

theorem treeBranchBlocks.child_subset {n : ℕ} (localBlocks : Finset ℕ)
    (childBlocks : Fin n → Finset ℕ) (i : Fin n) :
    childBlocks i ⊆ treeBranchBlocks localBlocks childBlocks := by
  intro a ha
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ha⟩)

theorem FusionOwnedTree.readAt {w : ℕ} {m n : Mem w} {b entry height upper : ℕ}
    {rows : List (ℕ × Val w)} {footprint : Finset ℕ}
    (h : FusionOwnedTree m b entry height upper rows footprint)
    (frame : ∀ j ∈ footprint, n.heap j = m.heap j) :
    FusionTreeRep n b entry height upper rows := by
  induction h with
  | @leaf entry upper blocks rows node =>
    have hRead (j : ℕ) (hj : j ∈ blocks.writes) : n.heap j = m.heap j :=
      frame j (Finset.mem_insert_of_mem hj)
    refine .leaf (node.descriptor.copyAt (frame _ (by simp))) (node.toSearch.copyAt ?_ ?_ ?_) node.upperBound
    · exact hRead _ (by simp [FusionLeafBlocks.writes])
    · exact hRead _ (by simp [FusionLeafBlocks.writes, WritableFusionLeaf.toSearch])
    · exact hRead _ (by simp [FusionLeafBlocks.writes])
  | @branch entry addr dataAddr upper height fences children desc node last aligned enough nonempty ranges
      childBlocks sepLocal sepChildren subtrees ih =>
    have hLocal (j : ℕ) (hj : j ∈ {entry, addr, node.keyAddr, dataAddr}) : n.heap j = m.heap j :=
      frame j (Finset.mem_union_left _ hj)
    refine .branch (desc.copyAt (hLocal _ (by simp))) (node.copyAt
      (hLocal _ (by simp)) (hLocal _ (by simp)) (hLocal _ (by simp))) last aligned enough nonempty ranges ?_
    intro j hj
    exact ih ⟨j, hj⟩ (fun a ha => frame a (treeBranchBlocks.child_subset _ childBlocks ⟨j, hj⟩ ha))

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

private def relabelSearchNode {w : ℕ} {m : Mem w} {addr dataAddr : ℕ} {keys : List ℕ}
    {values newValues : List (Val w)} (h : FusionSearchNode m addr dataAddr keys values)
    (he : values = newValues) : FusionSearchNode m addr dataAddr keys newValues :=
  he ▸ h

private theorem relabelSearchNode_keyAddr {w : ℕ} {m : Mem w} {addr dataAddr : ℕ}
    {keys : List ℕ} {values newValues : List (Val w)}
    (h : FusionSearchNode m addr dataAddr keys values) (he : values = newValues) :
    (relabelSearchNode h he).keyAddr = h.keyAddr := by
  cases he
  rfl

theorem FusionOwnedTree.copyAt {w : ℕ} {m n : Mem w} {b entry height upper : ℕ}
    {rows : List (ℕ × Val w)} {footprint : Finset ℕ}
    (h : FusionOwnedTree m b entry height upper rows footprint)
    (frame : ∀ j ∈ footprint, n.heap j = m.heap j) :
    FusionOwnedTree n b entry height upper rows footprint := by
  induction h with
  | leaf node => exact .leaf (node.copyAt frame)
  | @branch entry addr dataAddr upper height fences children desc node last aligned enough nonempty ranges
      childBlocks sepLocal sepChildren subtrees ih =>
    have localFrame (j : ℕ) (hj : j ∈ {entry, addr, node.keyAddr, dataAddr}) : n.heap j = m.heap j :=
      frame j (Finset.mem_union_left _ hj)
    refine .branch (desc.copyAt (localFrame _ (by simp)))
      (node.copyAt (localFrame _ (by simp)) (localFrame _ (by simp)) (localFrame _ (by simp)))
      last aligned enough nonempty ranges childBlocks sepLocal sepChildren ?_
    intro i
    exact ih i (fun a ha => frame a (treeBranchBlocks.child_subset _ childBlocks i ha))

/-- The ownership-preserving continuation of a routed leaf update. The
same footprint is available for the next operation on the resulting tree. -/
def FusionLeafCommit {w : ℕ} (m : Mem w) (b entry height upper x : ℕ)
    (rows : List (ℕ × Val w)) (footprint : Finset ℕ)
    (target bound : ℕ) (leafRows : List (ℕ × Val w)) (blocks : FusionLeafBlocks) : Prop :=
  ∀ (n : Mem w) (newLeaf : List (ℕ × Val w)) (replacement : Val w → Prop),
    FusionHeapFrame blocks.writes m n →
    WritableFusionLeaf n target blocks bound newLeaf →
    (0 < height → 0 < newLeaf.length) →
    (∀ item, item ∈ newLeaf ↔ if item.1 = x then replacement item.2 else item ∈ leafRows) →
    ∃ newRows, FusionOwnedTree n b entry height upper newRows footprint ∧
      (0 < newLeaf.length → 0 < newRows.length) ∧
      ∀ item, item ∈ newRows ↔ if item.1 = x then replacement item.2 else item ∈ rows

/-- Split the proof of an in-place operation into routing and commitment
of a same-address replacement. The selected write set is a subset of
the old tree's ownership footprint. -/
theorem FusionOwnedTree.planEdit {w : ℕ} {m : Mem w} {b entry height upper : ℕ}
    {rows : List (ℕ × Val w)} {footprint : Finset ℕ}
    (h : FusionOwnedTree m b entry height upper rows footprint) (x : ℕ) (hx : x ≤ upper) :
    ∃ target bound leafRows, ∃ blocks : FusionLeafBlocks,
      Nonempty (WritableFusionLeaf m target blocks bound leafRows) ∧
      blocks.writes ⊆ footprint ∧
      FusionEditPath m b x blocks.writes target bound leafRows entry height upper rows ∧
      FusionLeafCommit m b entry height upper x rows footprint target bound leafRows blocks := by
  induction h with
  | @leaf entry upper blocks rows node =>
    refine ⟨entry, upper, rows, blocks, ⟨node⟩, fun j hj => Finset.mem_insert_of_mem hj,
      .leaf node.toTree hx, ?_⟩
    intro n newLeaf replacement frame newNode hNonempty hEdit
    exact ⟨newLeaf, .leaf newNode, id, hEdit⟩
  | @branch entry addr dataAddr upper height fences children desc node last aligned enough nonempty ranges
      childBlocks sepLocal sepChildren subtrees ih =>
    let i := keyRank fences.toFinset x
    have hi : i < fences.length := rank_below_fence node.sorted (List.mem_of_getLast? last) hx
    have hit : i < children.length := aligned.symm ▸ hi
    let idx : Fin children.length := ⟨i, hit⟩
    obtain ⟨target, bound, leafRows, blocks, leaf, hSub, childPath, commit⟩ :=
      ih idx (rank_fence_contains node.sorted hi)
    have keepLocal (j : ℕ) (hj : j ∈ {entry, addr, node.keyAddr, dataAddr}) : j ∉ blocks.writes :=
      fun hm => Finset.disjoint_left.mp (sepLocal idx) (hSub hm) hj
    have keepChild (j : Fin children.length) (hj : j ≠ idx) : Disjoint (childBlocks j) blocks.writes :=
      (sepChildren hj).mono_right hSub
    have editPath : FusionEditPath m b x blocks.writes target bound leafRows entry (height + 1) upper
        (children.flatMap Prod.snd) := by
      refine .branch desc node last aligned enough nonempty ranges (keepLocal _ (by simp)) (keepLocal _ (by simp))
        (keepLocal _ (by simp)) (keepLocal _ (by simp)) hit ?_ childPath
      intro j hj hne
      refine ⟨childBlocks ⟨j, hj⟩, keepChild _ (fun he => hne (congrArg Fin.val he)), ?_⟩
      intro n frame
      exact (subtrees ⟨j, hj⟩).readAt frame
    refine ⟨target, bound, leafRows, blocks, leaf, hSub.trans (treeBranchBlocks.child_subset _ _ idx), editPath, ?_⟩
    intro n newLeaf replacement frame newNode hNonempty hEdit
    obtain ⟨next, hNext, hNextNonempty, hChildEdit⟩ :=
      commit n newLeaf replacement frame newNode (fun _ => hNonempty (Nat.succ_pos _)) hEdit
    have hNewNonempty := hNextNonempty (hNonempty (Nat.succ_pos _))
    let changed := children.set i (children[i].1, next)
    have hLen : changed.length = children.length := by simp [changed]
    let newPointers (j : Fin changed.length) : Fin children.length := ⟨j, hLen ▸ j.isLt⟩
    let newBlocks (j : Fin changed.length) : Finset ℕ := childBlocks (newPointers j)
    have unchangedFootprint : treeBranchBlocks {entry, addr, node.keyAddr, dataAddr} newBlocks =
        treeBranchBlocks {entry, addr, node.keyAddr, dataAddr} childBlocks := by
      ext j
      simp only [treeBranchBlocks, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (he | ⟨k, hk⟩)
        · exact Or.inl he
        · exact Or.inr ⟨newPointers k, hk⟩
      · rintro (he | ⟨k, hk⟩)
        · exact Or.inl he
        · exact Or.inr ⟨⟨k.val, hLen.symm ▸ k.isLt⟩, hk⟩
    have changedHit : ∀ (hj : i < changed.length), changed[i] = (children[i].1, next) := by
      intro hj
      simp [changed]
    have changedOther (j : ℕ) (hj : j < changed.length) (hne : j ≠ i) :
        changed[j] = children[j]'(hLen ▸ hj) := by
      simp [changed, List.getElem_set_ne, Ne.symm hne]
    have he : (changed.map fun c => Val.ptr (w := w) c.1) = children.map fun c => Val.ptr (w := w) c.1 := by
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (Val.ptr (w := w))) (set_child_fst children i hit next)
    let copied := node.copyAt (frame _ (keepLocal _ (by simp))) (frame _ (keepLocal _ (by simp)))
      (frame _ (keepLocal _ (by simp)))
    let nNode := relabelSearchNode copied he.symm
    have keyAddrEq : nNode.keyAddr = node.keyAddr := relabelSearchNode_keyAddr copied he.symm
    have nTree : FusionOwnedTree n b entry (height + 1) upper (changed.flatMap Prod.snd)
        (treeBranchBlocks {entry, addr, nNode.keyAddr, dataAddr} newBlocks) := by
      refine .branch (desc.copyAt (frame _ (keepLocal _ (by simp)))) nNode last (hLen.trans aligned)
        (hLen.symm ▸ enough) ?_ ?_ newBlocks ?_ ?_ ?_
      · intro j hj
        by_cases hji : j = i
        · subst j
          rw [changedHit]
          exact hNewNonempty
        · rw [changedOther j hj hji]
          exact nonempty j (hLen ▸ hj)
      · intro j hj item hm
        by_cases hji : j = i
        · subst j
          rw [changedHit] at hm
          by_cases he : item.1 = x
          · rw [he]
            exact ⟨rank_fence_contains node.sorted hi, fun l hl =>
              (rank_fence_iff fences node.sorted x l (hl.trans hi)).mp hl⟩
          · have hOld := (hChildEdit item).mp hm
            rw [if_neg he] at hOld
            exact ranges i hit item hOld
        · rw [changedOther j hj hji] at hm
          exact ranges j (hLen ▸ hj) item hm
      · intro j
        rw [keyAddrEq]
        exact sepLocal (newPointers j)
      · intro j k hne
        apply sepChildren
        intro he
        exact hne (Fin.ext (congrArg (fun index : Fin children.length => index.val) he))
      · intro j
        by_cases hji : j.val = i
        · have hJ : j = ⟨i, hLen.symm ▸ hit⟩ := Fin.ext hji
          subst j
          have hit' : i < changed.length := hLen.symm ▸ hit
          change FusionOwnedTree n b (changed[i]'hit').1 height (fences[i]'hi)
            (changed[i]'hit').2 (childBlocks idx)
          rw [changedHit]
          exact hNext
        · have he := changedOther j.val j.isLt hji
          change FusionOwnedTree n b (changed[j.val]'j.isLt).1 height (fences[j.val]'(aligned ▸ hLen ▸ j.isLt))
            (changed[j.val]'j.isLt).2 (childBlocks (newPointers j))
          rw [he]
          have hd : newPointers j ≠ idx := fun hv => hji (congrArg Fin.val hv)
          exact (subtrees (newPointers j)).copyAt
            (fun a ha => frame a (Finset.disjoint_left.mp (keepChild _ hd) ha))
    rw [keyAddrEq, unchangedFootprint] at nTree
    refine ⟨changed.flatMap Prod.snd, nTree, ?_,
      edit_preserves_entries fences children next node.sorted aligned ranges x replacement hit hChildEdit⟩
    intro _
    have hi' : i < changed.length := hLen.symm ▸ hit
    obtain ⟨item, hm⟩ := List.exists_mem_of_ne_nil next (List.ne_nil_of_length_pos hNewNonempty)
    exact List.length_pos_of_mem
      (List.mem_flatMap.mpr ⟨changed[i], List.getElem_mem hi', by simpa only [changedHit] using hm⟩)

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionEditPath.fitsLeaf {w : ℕ} {m : Mem w} {b x : ℕ} {writes : Finset ℕ}
    {target bound entry height upper : ℕ} {leafRows rows : List (ℕ × Val w)}
    (h : FusionEditPath m b x writes target bound leafRows entry height upper rows) : x ≤ bound := by
  induction h with
  | leaf old fits => exact fits
  | branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem FusionEditPath.copyHeap {w : ℕ} {m n : Mem w} {b x : ℕ} {writes : Finset ℕ}
    {target bound entry height upper : ℕ} {leafRows rows : List (ℕ × Val w)}
    (h : FusionEditPath m b x writes target bound leafRows entry height upper rows) (he : n.heap = m.heap) :
    FusionEditPath n b x writes target bound leafRows entry height upper rows := by
  induction h with
  | leaf old fits => exact .leaf (old.copy he) fits
  | branch desc node last aligned enough nonempty ranges hEntry hHead hKey hData hit siblings child ih =>
    refine .branch (desc.copy he) (node.copy he) last aligned enough nonempty ranges hEntry hHead hKey hData
      hit ?_ ih
    intro j hj hne
    obtain ⟨fp, hd, hf⟩ := siblings j hj hne
    exact ⟨fp, hd, fun a ha => hf a (fun q hq => (ha q hq).trans (congrFun he q))⟩

theorem FusionEditPath.route {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    {m : Mem w} {b x : ℕ} {writes : Finset ℕ} {target bound entry height upper : ℕ}
    {leafRows rows : List (ℕ × Val w)} (path : FusionEditPath m b x writes target bound leafRows entry height upper rows)
    (hw : 5 ≤ w) (hx : x < 2 ^ w) (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) :
    let out := run junk fusionTreeLookup ω ⟨0, m, .running⟩ (179 + 242 * height)
    out.status = .halted ∧ out.mem.heap = m.heap ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧
      out.mem.regs 150 = .ptr target ∧ out.mem.regs 151 = .word (BitVec.ofNat w x) :=
  fusion_tree_route_to_edit_leaf junk ω path hw hx hEntry hQuery

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

open FusionTrie

theorem FusionEditPath.membershipAtQuery {w : ℕ} {m : Mem w} {b x : ℕ} {writes : Finset ℕ}
    {target bound entry height upper : ℕ} {leafRows rows : List (ℕ × Val w)}
    (h : FusionEditPath m b x writes target bound leafRows entry height upper rows) (value : Val w) :
    (x, value) ∈ leafRows ↔ (x, value) ∈ rows := by
  induction h with
  | leaf old fits => rfl
  | @branch _ _ _ _ _ fences children desc node last align enough nonempty ranges hEntry hHead hKey hData hit
      siblings child ih =>
    exact ih.trans (rank_partitions_lookup fences children node.sorted align ranges x value hit)

def WritableFusionLeaf.copy {w : ℕ} {m n : Mem w} {entry upper : ℕ} {blocks : FusionLeafBlocks}
    {rows : List (ℕ × Val w)} (h : WritableFusionLeaf m entry blocks upper rows) (he : n.heap = m.heap) :
    WritableFusionLeaf n entry blocks upper rows :=
  h.copyAt (fun j _ => congrFun he j)

attribute [local irreducible] run

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
/-- A whole-tree insertion when the routed leaf has a spare slot.
The search visits the certified path, writes the leaf and preserves
all routing nodes and off-path subtrees. -/
theorem insertFusionTreeAtRoom_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (b entry height upper target bound x : ℕ) (blocks : FusionLeafBlocks)
    (rows leafRows : List (ℕ × Val w)) (value : Val w)
    (path : FusionEditPath m b x blocks.writes target bound leafRows entry height upper rows)
    (leaf : WritableFusionLeaf m target blocks bound leafRows)
    (hw : 5 ≤ w) (hFresh : x ∉ (leafRows.map Prod.fst).toFinset) (hRoom : leafRows.length < leaf.capacity)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) (hValue : m.regs 202 = value) :
    let out := run junk insertFusionTreeAtRoom ω ⟨0, m, .running⟩ (1163 + 242 * height)
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ FusionHeapFrame blocks.writes m out.mem ∧
      Nonempty (WritableFusionLeaf out.mem target blocks bound (insertLeafRow leafRows x value)) ∧
      ∃ newRows, FusionTreeRep out.mem b entry height upper newRows ∧
        ∀ item, item ∈ newRows ↔ item = (x, value) ∨ item ∈ rows := by
  intro out
  let start := m.setReg 210 (.word 1)
  have hw0 : w ≠ 0 := by omega
  have startRet : start.regs 210 ≠ .word 0 := by simp [start, Mem.setReg, hw0]
  have startEntry : start.regs 150 = .ptr entry := by simpa [start, Mem.setReg, Function.update] using hEntry
  have startQuery : start.regs 28 = .word (BitVec.ofNat w x) := by
    simpa [start, Mem.setReg, Function.update] using hQuery
  have startValue : start.regs 202 = value := by simpa [start, Mem.setReg, Function.update] using hValue
  have xInWord : x < 2 ^ w :=
    (path.fitsLeaf.trans_lt leaf.span).trans_le (Nat.pow_le_pow_right (by decide) leaf.valid.input_fit)
  let a := run junk fusionTreeLookup ω ⟨0, start, .running⟩ (179 + 242 * height)
  obtain ⟨aH, aHeap, aNext, aCoin, aPtr, aQuery⟩ :=
    (path.copyHeap (n := start) rfl).route junk ω hw xInWord startEntry startQuery
  have aKeep j (hj : 201 ≤ j) : a.mem.regs j = start.regs j :=
    run_preserves_high junk ω (show writesBelow fusionTreeLookup 201 = true by decide)
      ⟨0, start, .running⟩ (179 + 242 * height) j hj
  have aRet : a.mem.regs 210 ≠ .word 0 := by rwa [aKeep 210 (by decide)]
  have aValue : a.mem.regs 202 = value := (aKeep 202 (by decide)).trans startValue
  have aSpace : a.mem.space = m.space := by
    unfold Mem.space
    rw [aHeap, aNext]
    rfl
  let z := run junk insertFusionLeaf ω ⟨0, a.mem, .running⟩ 982
  obtain ⟨zH, zNext, zCoin, zSpace, zSizes, zFrame, ⟨zLeaf⟩⟩ :=
    insertFusionLeaf_correct junk ω a.mem target bound x blocks leafRows value (leaf.copy aHeap)
      hw path.fitsLeaf hFresh hRoom aPtr aQuery aValue
  have zFootprint : FusionHeapFrame blocks.writes m z.mem := fun j hj => (zFrame j hj).trans (congrFun aHeap j)
  have hNoLeaf (item : ℕ × Val w) (he : item.1 = x) : item ∉ leafRows := by
    intro hm
    apply hFresh
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨item, hm, he⟩)
  have hEdit (item : ℕ × Val w) :
      item ∈ insertLeafRow leafRows x value ↔ if item.1 = x then item.2 = value else item ∈ leafRows := by
    rw [mem_insertLeafRow]
    rcases item with ⟨q, v⟩
    by_cases he : q = x
    · subst q
      simp [hNoLeaf (x, v) rfl]
    · simp [he]
  have hNonempty : 0 < (insertLeafRow leafRows x value).length :=
    List.length_pos_of_mem ((mem_insertLeafRow leafRows x value (x, value)).mpr (Or.inl rfl))
  obtain ⟨newRows, newTree, _, hRows⟩ :=
    path.replace zFootprint (· = value) zLeaf.toTree (fun _ => hNonempty) hEdit
  have hNoRoot (v : Val w) : (x, v) ∉ rows :=
    fun hm => hNoLeaf (x, v) rfl ((path.membershipAtQuery v).mpr hm)
  have hMem (item : ℕ × Val w) : item ∈ newRows ↔ item = (x, value) ∨ item ∈ rows := by
    rw [hRows]
    rcases item with ⟨q, v⟩
    by_cases he : q = x
    · subst q
      simp [hNoRoot v]
    · simp [he]
  have trace : FragmentSequenceTrace junk ω 210 treeInsertAtRoomStages (1161 + 242 * height) start z.mem := by
    rw [show 1161 + 242 * height = (179 + 242 * height) + (982 + 0) by omega]
    exact .consChecked (by decide) (by decide) startRet aH
      (.consChecked (by decide) (by decide) aRet zH (.nil _))
  have hFirst : run junk insertFusionTreeAtRoom ω ⟨0, m, .running⟩ 1 = ⟨1, start, .running⟩ := by
    simp [run, step, insertFusionTreeAtRoom, treeInsertAtRoomPrologue, start]
  have hOut : out = ⟨1 + (linkSequence 210 1 treeInsertAtRoomStages).length, z.mem, .halted⟩ := by
    change run junk insertFusionTreeAtRoom ω ⟨0, m, .running⟩ (1163 + 242 * height) = _
    rw [show 1163 + 242 * height = 1 + ((1161 + 242 * height) + 1) by omega, run_add_steps, hFirst]
    exact trace.haltAt junk ω 210 treeInsertAtRoomPrologue
  rw [hOut]
  exact ⟨rfl, zNext.trans aNext, zCoin.trans aCoin, zSpace.trans aSpace, zSizes.trans (blockSizes_congr aHeap),
    zFootprint, ⟨zLeaf⟩, newRows, newTree, hMem⟩

end DynStrings.Supplement.FusionFields

namespace DynStrings.Supplement.FusionFields

/-- Whole-tree insertion on an owned tree, preserving the same physical
footprint and writable representation for the next operation. The
selected leaf must already have room for the new entry. -/
theorem insertOwnedFusionTreeAtRoom_correct {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (b entry height upper x : ℕ) (rows : List (ℕ × Val w)) (footprint : Finset ℕ)
    (value : Val w) (tree : FusionOwnedTree m b entry height upper rows footprint)
    (hw : 5 ≤ w) (hx : x ≤ upper) (hFresh : x ∉ rows.map Prod.fst)
    (hRoom : ∀ target bound leafRows blocks
      (leaf : WritableFusionLeaf m target blocks bound leafRows),
      FusionEditPath m b x blocks.writes target bound leafRows entry height upper rows →
      leafRows.length < leaf.capacity)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) (hValue : m.regs 202 = value) :
    let out := run junk insertFusionTreeAtRoom ω ⟨0, m, .running⟩ (1163 + 242 * height)
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ FusionHeapFrame footprint m out.mem ∧
      ∃ newRows, FusionOwnedTree out.mem b entry height upper newRows footprint ∧
        ∀ item, item ∈ newRows ↔ item = (x, value) ∨ item ∈ rows := by
  intro out
  obtain ⟨target, bound, leafRows, blocks, ⟨leaf⟩, hSub, path, commit⟩ := tree.planEdit x hx
  have hNoLeaf (v : Val w) : (x, v) ∉ leafRows :=
    fun hm => hFresh (List.mem_map.mpr ⟨(x, v), (path.membershipAtQuery v).mp hm, rfl⟩)
  have leafFresh : x ∉ (leafRows.map Prod.fst).toFinset := by
    intro hm
    obtain ⟨item, hItem, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    cases item with
    | mk q v =>
      change q = x at he
      subst q
      exact hNoLeaf v hItem
  obtain ⟨hH, hNext, hCoin, hSpace, hSizes, hFrame, ⟨newLeaf⟩, _⟩ :=
    insertFusionTreeAtRoom_correct junk ω m b entry height upper target bound x blocks rows leafRows value
      path leaf hw leafFresh (hRoom target bound leafRows blocks leaf path) hEntry hQuery hValue
  have hEdit (item : ℕ × Val w) : item ∈ insertLeafRow leafRows x value ↔
      if item.1 = x then item.2 = value else item ∈ leafRows := by
    rw [mem_insertLeafRow]
    rcases item with ⟨q, v⟩
    by_cases he : q = x
    · subst q
      simp [hNoLeaf v]
    · simp [he]
  have positive : 0 < (insertLeafRow leafRows x value).length :=
    List.length_pos_of_mem ((mem_insertLeafRow leafRows x value (x, value)).mpr (Or.inl rfl))
  obtain ⟨newRows, hTree, _, hNewRows⟩ := commit out.mem (insertLeafRow leafRows x value) (· = value)
    hFrame newLeaf (fun _ => positive) hEdit
  refine ⟨hH, hNext, hCoin, hSpace, hSizes, (fun j hj => hFrame j (fun hIn => hj (hSub hIn))),
    newRows, hTree, ?_⟩
  intro item
  rw [hNewRows]
  rcases item with ⟨q, v⟩
  by_cases he : q = x
  · subst q
    have hNo : (x, v) ∉ rows := fun hm => hFresh (List.mem_map.mpr ⟨(x, v), hm, rfl⟩)
    simp [hNo]
  · simp [he]

end DynStrings.Supplement.FusionFields

open DynStrings.Supplement DynStrings.Supplement.FusionFields DynStrings.Supplement.FusionTrie

theorem solution {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (m : Mem w) (b entry height upper x : ℕ) (rows : List (ℕ × Val w)) (footprint : Finset ℕ)
    (value : Val w) (tree : FusionOwnedTree m b entry height upper rows footprint)
    (hw : 5 ≤ w) (hx : x ≤ upper) (hFresh : x ∉ rows.map Prod.fst)
    (hRoom : ∀ target bound leafRows blocks
      (leaf : WritableFusionLeaf m target blocks bound leafRows),
      FusionEditPath m b x blocks.writes target bound leafRows entry height upper rows →
      leafRows.length < leaf.capacity)
    (hEntry : m.regs 150 = .ptr entry) (hQuery : m.regs 28 = .word (BitVec.ofNat w x)) (hValue : m.regs 202 = value) :
    let out := run junk insertFusionTreeAtRoom ω ⟨0, m, .running⟩ (1163 + 242 * height)
    out.status = .halted ∧ out.mem.next = m.next ∧ out.mem.coin = m.coin ∧ out.mem.space = m.space ∧
      blockSizes out.mem = blockSizes m ∧ FusionHeapFrame footprint m out.mem ∧
      ∃ newRows, FusionOwnedTree out.mem b entry height upper newRows footprint ∧
        ∀ item, item ∈ newRows ↔ item = (x, value) ∨ item ∈ rows :=
  insertOwnedFusionTreeAtRoom_correct junk ω m b entry height upper x rows footprint value tree hw hx hFresh hRoom hEntry hQuery hValue
