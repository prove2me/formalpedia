-- Prove2me | solution 1 for Poly1305BoringsslV2.finishOk_rep
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T11:47:45.977132+00:00
-- url     : https://prove2.me/submissions/eb9aed52-8f00-4f86-9711-d8fb8fc6e406

import Mathlib.Tactic.IntervalCases
import Definitions.hex_2d.hex_a3.Def_Poly1305BoringsslV2_Spec
import Mathlib.Tactic.Ring
import Definitions.hex_2c.hex_65.Def_Poly1305BoringsslV2_Rep
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Theorems.hex_f9.hex_e6.Thm_Poly1305BoringsslV2_internalOk_poly1305_update_rw

section
/-! # Instruction fetch for the placed `boringsslPoly1305` text block -/

namespace Poly1305Boringssl.ProofV2

set_option maxRecDepth 100000

open Arm64 Arm64.Obj

/-- The placed program the goal talks about. -/
def prog (pl : Placement) : Program := Poly1305BoringsslV2.boringsslPoly1305Lib.program pl (fun _ => none) (fun _ => none)

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

set_option maxRecDepth 100000 in
theorem code_length : Poly1305BoringsslV2.boringsslPoly1305PlacedCode.length = 1144 := by rfl

theorem patched_length (pl : Placement) : (Poly1305BoringsslV2.boringsslPoly1305Text.patched pl).length = 1144 := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  simp only [length_bytesOfWordLE]
  show (List.map (fun _ => 4) (List.range (Poly1305BoringsslV2.boringsslPoly1305PlacedCode.length / 4))).sum = 1144
  rw [code_length]; rfl

theorem hook_none (pl : Placement) (pc : BitVec 64) : (prog pl).externAt? pc = none := by
  simp [prog, Program.externAt?, Program.hookAtOff?, PlacedLib.program, Poly1305BoringsslV2.boringsslPoly1305Lib, Poly1305BoringsslV2.boringsslPoly1305Text]

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {m : Memory} (hCL : (prog pl).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 1144) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (prog pl).code.length = 1144 := patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (prog pl).base + BitVec.ofNat 64 (off + k) := by
    show _ = pl.base + _
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := Poly1305BoringsslV2.boringsslPoly1305Text) (pl := pl) hal
    (by rw [show Poly1305BoringsslV2.boringsslPoly1305Text.code = Poly1305BoringsslV2.boringsslPoly1305PlacedCode from rfl, code_length]; exact hlen)
  have e1 : (prog pl).code[off + k]'(by omega) =
      (((Poly1305BoringsslV2.boringsslPoly1305Text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop]; rfl
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

theorem fetch_word {pl : Placement} {m : Memory} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    (hCL : (prog pl).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 1144) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off) := by
  have hb4 : pl.base.toNat % 4 = 0 := by
    have := hP.text.base_aligned; simpa [Poly1305BoringsslV2.boringsslPoly1305Lib, Poly1305BoringsslV2.boringsslPoly1305Text] using this
  have hnw : pl.base.toNat + 1144 ≤ 2 ^ 64 := by
    have := hP.text.no_wrap
    have hl : Poly1305BoringsslV2.boringsslPoly1305Text.code.length = 1144 := code_length
    rw [show Poly1305BoringsslV2.boringsslPoly1305Lib.text = Poly1305BoringsslV2.boringsslPoly1305Text from rfl, hl] at this
    exact this
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none, Option.isSome_none, Bool.false_eq_true, if_false, hpc,
    ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end Poly1305Boringssl.ProofV2
end

section
/-! # Abstract machine states and single-step plumbing

Every state reached by `poly1305_update` is `mkS s0 pc sp m ps r`: the entry state `s0` with
`pc`, `sp`, memory `m`, flags `ps` and the registers `x1..x18` (given by `r k` for `1 ≤ k ≤ 18`)
replaced. `x0`, `x19..x30` and everything else stay those of `s0`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

/-- Register `k ∈ [1, 18]` is a scratch register of the abstraction. -/
def Ok (i : BitVec 5) : Prop := 1 ≤ i.toNat ∧ i.toNat ≤ 18

instance (i : BitVec 5) : Decidable (Ok i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Update of the scratch register function. -/
def upd (r : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun j => if j = k then v else r j

@[simp] theorem upd_same (r : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : upd r k v k = v := by
  simp [upd]

def mkRegs (rf : RegFile) (r : Nat → BitVec 64) : RegFile :=
  ⟨fun i => if 1 ≤ i.toNat ∧ i.toNat ≤ 18 then r i.toNat else rf.regs i⟩

/-- The abstract state. -/
def mkS (s0 : State) (pc sp : BitVec 64) (m : Memory) (ps : PState) (r : Nat → BitVec 64) : State :=
  { s0 with regs := mkRegs s0.regs r, pc := pc, sp := sp, mem := m, pstate := ps }

section lemmas
variable (s0 : State) (pc sp : BitVec 64) (m : Memory) (ps : PState) (r : Nat → BitVec 64)

@[simp] theorem mkS_mem : (mkS s0 pc sp m ps r).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc sp m ps r).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc sp m ps r).sp = sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc sp m ps r).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc sp m ps r).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc sp m ps r).vregs = s0.vregs := rfl

@[simp] theorem rd_xzr : (mkS s0 pc sp m ps r).readReg64 .xzr = 0#64 := rfl
@[simp] theorem rd_sp : (mkS s0 pc sp m ps r).readReg64 .sp = sp := rfl

@[simp] theorem wr_xzr (v : BitVec 64) : (mkS s0 pc sp m ps r).writeReg64 .xzr v = mkS s0 pc sp m ps r := rfl
@[simp] theorem wr_sp (v : BitVec 64) : (mkS s0 pc sp m ps r).writeReg64 .sp v = mkS s0 pc v m ps r := rfl
@[simp] theorem mkS_advancePC : (mkS s0 pc sp m ps r).advancePC = mkS s0 (pc + 4#64) sp m ps r := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc sp m ps r).setPC q = mkS s0 q sp m ps r := rfl
@[simp] theorem mkS_setPState (q : PState) : (mkS s0 pc sp m ps r).setPState q = mkS s0 pc sp m q r := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc sp m ps r).setMem q = mkS s0 pc sp q ps r := rfl

end lemmas

/-! ## Steps utilities -/

end Poly1305Boringssl.ProofV2
end

section
/-! # Memory: byte writes, the written region, and the memory invariant `MemOk`

The routine writes only the accumulator bytes `[x0 + 36, x0 + 56)` and its stack frame
`[sp0 - 16, sp0)` (the region `W`). `MemOk s0 m`: every cell outside `W` is that of `s0.mem`, and
every byte of `W` is mapped read-write (not lazy-free, anonymity unchanged), as in `s0.mem`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

section write8
variable (m : Memory) (a b : BitVec 64) (v : BitVec 8)

end write8

/-! ## Permission checks over ranges -/

/-! ## Code stays loaded -/

end Poly1305Boringssl.ProofV2
end

section
/-! # The instruction at each address of `poly1305_update` (block offsets 0x16c..0x340)

Generated from `decode (wordAt off)`; each lemma is `rfl` after `fetch_word` and
`patchedWord_plain` (no relocation lies inside the block). -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

set_option maxRecDepth 100000

section
variable {pl : Placement} {s0 : State} {m : Memory}

end

end Poly1305Boringssl.ProofV2
end

section
/-! # One reachability lemma per instruction shape

`Reach pl Q s`: from `s` the placed program reaches a state satisfying `Q`. Each `r_*` lemma
reduces `Reach` at an abstract state to `Reach` at its successor. Register indices are generic
(`Ok` side conditions are discharged by `decide`). -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

section
variable (svc : State → State) (s : State)
end

variable {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
  {ps : PState} {r : Nat → BitVec 64}

/-! ## Arithmetic and logic -/

/-! ## Branches -/

end Poly1305Boringssl.ProofV2
end

section
/-! # Reachability lemmas for the loads and stores of `poly1305_update` -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

variable {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
  {ps : PState} {r : Nat → BitVec 64}

end Poly1305Boringssl.ProofV2
end

section
/-! # Addresses of the state words, region membership, word reads over writes -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

/-! ## Words over writes -/

end Poly1305Boringssl.ProofV2
end

section
/-! # Bytes, words and RFC 8439's block loop

`read32` as a sum of bytes, `leBytesToNum` as a positional sum, and the recursion of `accumulate`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

/-! ## RFC 8439's loop -/

theorem accumulate_nil (R a : Nat) : accumulate R a [] = a := rfl

theorem accumulate_short (R a : Nat) (L : List (BitVec 8)) (h0 : 0 < L.length) (h : L.length ≤ 16) :
    accumulate R a L = R * (a + leBytesToNum (L ++ [1#8])) % p1305 := by
  have : (L.length + 15) / 16 = 1 := by omega
  simp [accumulate, this, List.take_of_length_le h]

theorem accumulate_long (R a : Nat) (L : List (BitVec 8)) (h : 16 ≤ L.length) :
    accumulate R a L = accumulate R (R * (a + leBytesToNum (L.take 16 ++ [1#8])) % p1305) (L.drop 16) := by
  have e : (L.length + 15) / 16 = ((L.drop 16).length + 15) / 16 + 1 := by simp; omega
  unfold accumulate
  rw [e, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero]
  congr 1
  funext x y
  rw [List.drop_drop]
  rw [show 16 * y.succ = 16 + 16 * y by omega]

theorem accumulate_mod (R a a' : Nat) (L : List (BitVec 8)) (h : a % p1305 = a' % p1305) :
    accumulate R a L % p1305 = accumulate R a' L % p1305 := by
  by_cases h0 : L.length = 0
  · rw [List.length_eq_zero_iff.mp h0]; simpa [accumulate_nil] using h
  · have hpos : 0 < L.length := by omega
    have step : ∀ b, R * (a + b) % p1305 = R * (a' + b) % p1305 := by
      intro b; rw [Nat.mul_mod, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod]
    by_cases hl : 16 ≤ L.length
    · rw [accumulate_long R a L hl, accumulate_long R a' L hl, step]
    · rw [accumulate_short R a L hpos (by omega), accumulate_short R a' L hpos (by omega), step]

end Poly1305Boringssl.ProofV2
end

section
set_option autoImplicit false


namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalCall

open Arm64 Arm64.Obj

/-- The placed program of the goal (externs and overrides empty). -/
abbrev prog (pl : Placement) : Program := Poly1305Boringssl.ProofV2.prog pl

/-! ## Abstract states

Every state is `mkS s0 pc r sp ps m v`: `s0` with the program counter, all general registers
(`r i` for `i ≠ 31`), the stack pointer, the flags, the memory and the vector registers replaced.
After a call, rebase on the returned state with `mkS_self`. -/

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
theorem mkS_regs : (mkS s0 pc r sp ps m v).regs = ⟨r⟩ := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

end

theorem readGpr_unfold (s : State) (i : BitVec 5) :
    s.readReg64 (.gpr i) = if i = 31#5 then 0#64 else s.regs.regs i := by
  simp [State.readReg64, RegFile.read]

/-! ## Running with the code loaded

`Run pl s Q`: if the code is loaded in `s`, execution reaches a state satisfying `Q`. The code
stays loaded along any execution (`Arm64Facts.steps_codeLoaded_v2`), so each step lemma hands the
continuation a `Run` goal again. -/

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

def Run (pl : Placement) (s : State) (Q : State → Prop) : Prop :=
  (prog pl).CodeLoaded s.mem → ∃ sf, Steps (prog pl) s sf ∧ Q sf

theorem Run.done {pl : Placement} {s : State} {Q : State → Prop} (h : Q s) : Run pl s Q :=
  fun _ => ⟨s, Steps.refl s, h⟩

theorem Run.steps {pl : Placement} {s s' : State} {Q : State → Prop} (h1 : Steps (prog pl) s s')
    (h : Run pl s' Q) : Run pl s Q := fun hCL => by
  obtain ⟨sf, hst, hq⟩ := h (Arm64Facts.steps_codeLoaded_v2 h1 hCL)
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

theorem Run.congr {pl : Placement} {s s' : State} {Q : State → Prop} (h : s' = s)
    (H : Run pl s' Q) : Run pl s Q := by subst h; exact H

/-- One instruction. -/
theorem Run.exec {pl : Placement} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : (prog pl).CodeLoaded s.mem → (prog pl).fetchMem s.mem s.pc = some i)
    (h : Run pl (execInstWithSvc (evalSvc (prog pl).svc) i s) Q) : Run pl s Q := fun hCL => by
  have hst : Step (prog pl) s (execInstWithSvc (evalSvc (prog pl).svc) i s) := Step.exec hrun (hf hCL)
  exact Run.steps (Steps.step hst (Steps.refl _)) h hCL

/-- One instruction at an abstract state. -/
theorem Run.mk {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some i)
    (h : Run pl (execInstWithSvc (evalSvc (prog pl).svc) i (mkS s0 pc r sp ps m v)) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q :=
  Run.exec hrun hf h

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Fetching from the placed text block (1144 bytes) -/

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : Poly1305BoringsslV2.boringsslPoly1305Text.relocAt? off = none) :
    Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off =
      Poly1305BoringsslV2.boringsslPoly1305Text.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-- Fetch at a plain (unrelocated) offset. The hypothesis `h` is closed by `decide`. -/
theorem fetch_at {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {m : Memory} {off : Nat} {inst : Instr}
    (h : (off % 4 = 0 ∧ off + 4 ≤ 1144) ∧ Poly1305BoringsslV2.boringsslPoly1305Text.relocAt? off = none ∧
      decode (Poly1305BoringsslV2.boringsslPoly1305Text.wordAt off) = some inst)
    (hCL : (prog pl).CodeLoaded m) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) = some inst := by
  rw [Poly1305Boringssl.ProofV2.fetch_word hP hCL h.1.1 h.1.2, patchedWord_plain _ h.2.1]
  exact h.2.2

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_b_class (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide),
    beq_false_of_mask hK (C := 0x11000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x12000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x12800000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x13000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x13800000#32) (M := 0x7f800000#32) (by decide), hK]
  cases h : w.getLsbD 31 <;> simp [h]

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem lo_bits2 (D : BitVec 64) (h : D.toNat % 4 = 0) : ∀ i, i < 2 → D.getLsbD i = false := by
  intro i hi
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize D.toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

/-- A relocated `BL` (template `0x94000000`) calls its target. -/
theorem decode_branchWord_bl {P T : BitVec 64} (hr : BranchInRange P T) :
    decode (branchWord 0x94000000#32 P T) = some (.bl (T - P)) := by
  have hm : ((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32))
      &&& 0x7c000000#32 = 0x14000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp
  have h31 : ((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32)).getLsbD 31
      = true := by simp
  have hoff : ((((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32)).extractLsb' 0 26).signExtend 64)
      <<< 2 = T - P := by
    have hlo := lo_bits2 _ hr.1
    have hhi := hi_bits27 _ hr.2.1 hr.2.2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm | rfl
  rw [branchWord, decode_b_class _ hm, h31, if_pos rfl, hoff]

/-- The `bl sym` at offset `off` (a `call26` relocation to the block symbol `sym` at offset `tgt`):
fetched as `bl (base + tgt - (base + off))`. All hypotheses but `hCL` close by `decide`/`rfl`. -/
theorem fetch_bl {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {m : Memory} {off tgt : Nat} (sym : String)
    (hal : off % 4 = 0 ∧ off + 4 ≤ 1144)
    (hr : Poly1305BoringsslV2.boringsslPoly1305Text.relocAt? off = some { off := off, kind := .call26, sym := sym })
    (hmem : ({ off := off, kind := .call26, sym := sym } : RelocEntry) ∈ Poly1305BoringsslV2.boringsslPoly1305Text.relocs)
    (hw : Poly1305BoringsslV2.boringsslPoly1305Text.wordAt off = 0x94000000#32)
    (hlk : lookup sym Poly1305BoringsslV2.boringsslPoly1305Text.symbols = some tgt)
    (hb2b : Poly1305BoringsslV2.boringsslPoly1305Text.b2bNext? { off := off, kind := .call26, sym := sym } = none)
    (hrel1 : Poly1305BoringsslV2.boringsslPoly1305Text.relaxableAt off = false)
    (hrel2 : Poly1305BoringsslV2.boringsslPoly1305Text.relaxableAt (off - 4) = false)
    (hwk : Poly1305BoringsslV2.boringsslPoly1305Text.weakRefs = [])
    (hCL : (prog pl).CodeLoaded m) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.base + BitVec.ofNat 64 tgt - (pl.base + BitVec.ofNat 64 off))) := by
  rw [Poly1305Boringssl.ProofV2.fetch_word hP hCL hal.1 hal.2]
  have htg : Poly1305BoringsslV2.boringsslPoly1305Text.target pl { off := off, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := by
    rw [CodeBlock.target, CodeBlock.resolve]; simp only [hlk]
    simp [addSignedAddr]
  have hT : Poly1305BoringsslV2.boringsslPoly1305Text.relocTarget pl off { off := off, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := by
    rw [CodeBlock.relocTarget, hb2b]
    split <;> simp_all
  have hpl : Poly1305BoringsslV2.boringsslPoly1305Text.Placeable pl := hP.text
  have hrange : BranchInRange (pl.base + BitVec.ofNat 64 off) (pl.base + BitVec.ofNat 64 tgt) := by
    have h := (hpl.relocs_ok _ hmem).2.2
    rw [hT] at h
    exact h
  have hpw : Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off =
      branchWord 0x94000000#32 (pl.base + BitVec.ofNat 64 off) (pl.base + BitVec.ofNat 64 tgt) := by
    have hr1 : Poly1305BoringsslV2.boringsslPoly1305Text.relaxedAt pl off = false := by
      simp [CodeBlock.relaxedAt, hrel1]
    have hr2 : (decide (4 ≤ off) && Poly1305BoringsslV2.boringsslPoly1305Text.relaxedAt pl (off - 4)) = false := by
      simp [CodeBlock.relaxedAt, hrel2]
    have hu : Poly1305BoringsslV2.boringsslPoly1305Text.undefWeakBranch pl
        { off := off, kind := .call26, sym := sym } = false := by
      simp [CodeBlock.undefWeakBranch, hwk]
    rw [CodeBlock.patchedWord]
    simp only [hr, hr1, hr2, hw, hu, hT, Bool.false_eq_true, if_false]
    simp [RelocKind.isGotOrTlsIe, patchRelocWord]
  rw [hpw, decode_branchWord_bl hrange]

/-- The block routine's name and address. -/
abbrev blockName : String :=
  "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [boringssl_poly1305]"

/-- A `bl` to the block routine at text offset `off` (one of the three `call26` sites 268, 300, 876). -/
theorem fetch_bl_block {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {m : Memory} {off : Nat} (hoff : off = 268 ∨ off = 300 ∨ off = 876)
    (hCL : (prog pl).CodeLoaded m) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.base + BitVec.ofNat 64 364 - (pl.base + BitVec.ofNat 64 off))) := by
  rcases hoff with rfl | rfl | rfl <;>
    exact fetch_bl hP blockName ⟨by decide, by decide⟩ (by rfl) (by decide) (by rfl) (by rfl)
      (by rfl) (by rfl) (by rfl) (by rfl) hCL

/-! ## Calling a function through its contract -/

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

theorem ex_bl {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  simp (config := { decide := true }) only [readGpr_unfold, mkS_regs, Reg.fp, if_false] at a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  all_goals first | exact a19 | exact a20 | exact a21 | exact a22 | exact a23 | exact a24 | exact a25 | exact a26 | exact a27 | exact a28 | exact a29

/-- **The call rule.** A `bl` at `pc` to a function with contract `spec` at `tgt` (panic, exit and
out-of-memory forbidden, as in the default `Spec`), with the caller's remaining heap as frame `F`:
it suffices to continue from every returned state `sf` (running, at `pc + 4`, same `sp`,
callee-saved registers and `d8..d15` as before, memory satisfying the callee's post with `F`).
Everything else about `sf` (`x0..x18`, `x30`, flags, other vector registers) is unknown. -/
theorem Run.call {α : Type} {pl : Placement} (spec : Spec α) {tgt : BitVec 64}
    (hOk : subroutine_ok (prog pl) tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (x : α) (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.bl (tgt - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hpre : m ⊨ spec.pre x (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp →
      KeptRegs sf r → calleeSavedVRegs sf = VRegFile.calleeSaved ⟨v⟩ →
      (sf.mem ⊨ spec.post x (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Run pl sf Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf ?_
  rw [ex_bl]
  have epc : pc + (tgt - pc) = tgt := by bv_omega
  rw [epc]
  set s1 := mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v with hs1
  intro hCL
  obtain ⟨sf, hsteps, hout⟩ := hOk x F s1 rfl hrun hpre (by simp [hs1, hal]) hCL
  refine Run.steps hsteps ?_ hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  have hpc' : sf.pc = pc + 4#64 := by rw [hpcf]; simp [hs1, upd_apply]
  have hsp' : sf.sp = sp := by rw [hspf]; rfl
  refine hcont sf hrunf hpc' hsp' ?_ ?_ hpost
  · intro k hk1 hk2
    have := kept_of_cs hcs k hk1 hk2
    rw [this, upd_apply, if_neg]
    intro e; subst e; simp at hk2
  · have := hcs.2.2.2.2.2.2.2.2.2.2.2
    rw [this]; rfl

end Poly1305BoringsslV2.GoalCall
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalCall

open Arm64 Arm64.Obj

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Owned bytes are readable and writable. -/
theorem sat_bytes_canRW {m : Memory} {a : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ K) ∗ F) : m.canRead a K.length = true ∧ m.canWrite a K.length = true := by
  refine ⟨canRead_of fun i hi => ?_, canWrite_of fun i hi => (sat_bytes_read hs i hi).2.1⟩
  have := sat_bytes_read hs i hi
  rw [this.2.1]; exact ⟨rfl, this.2.2⟩

/-! ## Words as byte lists -/

/-- The 4 little-endian bytes of a 32-bit word. -/
def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

theorem leBytesToNum_unpack64 (v : BitVec 64) :
    Poly1305Boringssl.leBytesToNum (unpack64 v) = v.toNat := by
  simp only [unpack64, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem or8 (x y : Nat) (hy : y < 2 ^ 8) : x <<< 8 ||| y = x * 2 ^ 8 + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]

/-! ## Reads and writes of a whole small list -/

theorem list4 {K : List (BitVec 8)} (h : K.length = 4) :
    ∃ b0 b1 b2 b3, K = [b0, b1, b2, b3] := by
  match K, h with
  | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩

theorem list8 {K : List (BitVec 8)} (h : K.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, K = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match K, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem sat32_read {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 4) :
    (m.read32 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 4 = true ∧
      m.canWrite p 4 = true := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  have rw4 := sat_bytes_canRW hs
  refine ⟨?_, rw4.1, rw4.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  simp only [Memory.read32]
  rw [h0, h1, h2, h3]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt]
  omega

theorem sat32_write {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 4) (w : BitVec 32) :
    m.write32 p w ⊨ (p ↦ₛ unpack32 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s3
  simp only [Memory.write32, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  convert s3 using 3
  simp [unpack32]

theorem sat64_read' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) :
    (m.read64 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 8 = true ∧
      m.canWrite p 8 = true := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  have rw8 := sat_bytes_canRW hs
  refine ⟨?_, rw8.1, rw8.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  have h4 := (sat_bytes_read hs 4 (by simp)).1
  have h5 := (sat_bytes_read hs 5 (by simp)).1
  have h6 := (sat_bytes_read hs 6 (by simp)).1
  have h7 := (sat_bytes_read hs 7 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Memory.read64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt, or8 _ _ b3.isLt, or8 _ _ b4.isLt,
    or8 _ _ b5.isLt, or8 _ _ b6.isLt]
  omega

theorem sat64_write' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) (w : BitVec 64) :
    m.write64 p w ⊨ (p ↦ₛ unpack64 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp; omega) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp; omega) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp; omega) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp; omega) (w.extractLsb' 56 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  convert s7 using 3
  simp [unpack64]

/-- Reading back a stored 64-bit word. -/
theorem sat64_read_unpack {m : Memory} {p v : BitVec 64} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ unpack64 v) ∗ F) : m.read64 p = v ∧ m.canRead p 8 = true := by
  have h := sat64_read' hs (by simp)
  rw [leBytesToNum_unpack64] at h
  exact ⟨BitVec.eq_of_toNat_eq h.1, h.2.1⟩

/-! ## Focusing on a slice of an owned list -/

theorem sat_focus {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + n ≤ L.length) :
    m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ (L.drop i).take n) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F) := by
  rw [pointsToBytes_split a L i (by omega),
    pointsToBytes_split (a + BitVec.ofNat 64 i) (L.drop i) n (by simp; omega),
    List.drop_drop, pc_add] at hs
  exact Satisfies.of_eq hs

theorem sat_unfocus {m : Memory} {a : BitVec 64} {L K : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ K) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F))
    (hK : K.length = n) (hi : i + n ≤ L.length) :
    m ⊨ (a ↦ₛ (L.take i ++ K ++ L.drop (i + n))) ∗ F := by
  rw [pointsToBytes_append, pointsToBytes_append, List.length_append, List.length_take, hK,
    Nat.min_eq_left (by omega)]
  exact Satisfies.of_eq hs

/-- A 32-bit word inside an owned list: its value, and that it is readable and writable. -/
theorem sat_read32_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 4 ≤ L.length) :
    (m.read32 (a + BitVec.ofNat 64 i)).toNat = Poly1305Boringssl.u32At L i ∧
      m.canRead (a + BitVec.ofNat 64 i) 4 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 4 = true :=
  sat32_read (sat_focus hs hi) (by simp; omega)

theorem sat_write32_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 4 ≤ L.length) (w : BitVec 32) :
    m.write32 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack32 w ++ L.drop (i + 4))) ∗ F :=
  sat_unfocus (sat32_write (sat_focus hs hi) (by simp; omega) w) (unpack32_length w) hi

theorem sat_read64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) :
    (m.read64 (a + BitVec.ofNat 64 i)).toNat = Poly1305Boringssl.leBytesToNum ((L.drop i).take 8) ∧
      m.canRead (a + BitVec.ofNat 64 i) 8 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 8 = true :=
  sat64_read' (sat_focus hs hi) (by simp; omega)

theorem sat_write64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (w : BitVec 64) :
    m.write64 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack64 w ++ L.drop (i + 8))) ∗ F :=
  sat_unfocus (sat64_write' (sat_focus hs hi) (by simp; omega) w) (unpack64_length w) hi

/-- A stored 64-bit word read back: `L` holds `unpack64 v` at `i`. -/
theorem sat_read64_unpack_at {m : Memory} {a v : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat} (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (hv : (L.drop i).take 8 = unpack64 v) :
    m.read64 (a + BitVec.ofNat 64 i) = v ∧ m.canRead (a + BitVec.ofNat 64 i) 8 = true := by
  have h := sat_focus hs hi (n := 8)
  rw [hv] at h
  exact sat64_read_unpack h

end Poly1305BoringsslV2.GoalCall
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalCall

open Arm64 Arm64.Obj

section
variable {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- Finish a step whose effect is `upd r d val`, naming `val`. -/
theorem r_gen {i : Instr} {d : BitVec 5} {val : BitVec 64} {E : Nat}
    (hrun : s0.status = .Running) (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some i)
    (hex : execInstWithSvc (evalSvc (prog pl).svc) i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d val) sp ps m v)
    (hv : val.toNat = E)
    (h : ∀ w : BitVec 64, w.toNat = E → Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (by rw [hex]; exact h val hv)

section
variable (svc : State → State) (s : State)
theorem ex_addSubImm (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm : BitVec 12) (sh : Bool) :
    execInstWithSvc svc (.addSubImm w op rd rn imm sh) s = execAddSubImm w op rd rn imm sh s := rfl
theorem ex_addSubShift (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.addSubShift w op rd rn rm sh a) s = execAddSubShift w op rd rn rm sh a s := rfl
theorem ex_addSubCarry (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) :
    execInstWithSvc svc (.addSubCarry w op rd rn rm) s = execAddSubCarry w op rd rn rm s := rfl
theorem ex_logicalShift (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.logicalShift w op rd rn rm sh a) s = execLogicalShift w op rd rn rm sh a s := rfl
theorem ex_logicalImm (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm w op rd rn mask) s = execLogicalImm w op rd rn mask s := rfl
theorem ex_bitfield (w : RegWidth) (op : BitfieldOp) (rd rn : Reg) (a b : Nat) :
    execInstWithSvc svc (.bitfield w op rd rn a b) s = execBitfield w op rd rn a b s := rfl
theorem ex_ldr (w : RegWidth) (sz : MemWidth) (sg : Bool) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldr w sz sg rt a) s = execLdr w sz sg rt a s := rfl
theorem ex_str (sz : MemWidth) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.str sz rt a) s = execStr sz rt a s := rfl
theorem ex_ldp (w : RegWidth) (sg : Bool) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldp w sg r1 r2 a) s = execLdp w sg r1 r2 a s := rfl
theorem ex_stp (w : RegWidth) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.stp w r1 r2 a) s = execStp w r1 r2 a s := rfl
theorem ex_cbz (w : RegWidth) (nz : Bool) (rt : Reg) (off : BitVec 64) :
    execInstWithSvc svc (.cbz w nz rt off) s =
      (let val := s.readReg w rt
       let cond := if nz then (val == 0#64) != true else val == 0#64
       if cond then s.setPC (s.pc + off) else s.advancePC) := rfl
theorem ex_ret (rn : Reg) : execInstWithSvc svc (.ret rn) s = s.setPC (s.readReg64 rn) := rfl
end

/-! ## Normalising nested `%` (simp set for the value proofs) -/
theorem mm_a (x : Nat) : x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_b (x : Nat) : x % 2 ^ 32 % 2 ^ 33 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_c (x : Nat) : x % 2 ^ 33 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_d (x : Nat) : x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_e (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 64 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_f (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 32 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_g (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 33 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_h (x : Nat) : x % 2 ^ 64 % 2 ^ 64 = x % 2 ^ 64 := Nat.mod_mod _ _
theorem mm_i (x : Nat) : x % 2 ^ 32 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod _ _

/-- `x % 2^32 ||| 0xfc000000 = 0xfc000000 + x % 2^26`. -/
theorem or_fc (x : Nat) : x % 2 ^ 32 ||| 0xfc000000 = 0xfc000000 + x % 2 ^ 26 := by
  have h1 : x % 2 ^ 32 = (x % 2 ^ 32 / 2 ^ 26) <<< 26 + x % 2 ^ 26 := by
    rw [Nat.shiftLeft_eq]; omega
  have hA : x % 2 ^ 32 / 2 ^ 26 < 64 := by omega
  have hy : x % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  rw [h1, Nat.shiftLeft_add_eq_or_of_lt hy, show (0xfc000000 : Nat) = 63 <<< 26 by decide,
    Nat.shiftLeft_add_eq_or_of_lt hy, Nat.or_assoc, Nat.or_comm (x % 2 ^ 26), ← Nat.or_assoc,
    ← Nat.shiftLeft_or_distrib]
  congr 2
  generalize x % 2 ^ 32 / 2 ^ 26 = A at hA
  interval_cases A <;> rfl

theorem and_m26 (x : Nat) : (x % 2 ^ 32 &&& 288230371923853311 % 2 ^ 64) % 2 ^ 32 = x % 2 ^ 26 := by
  rw [Nat.and_mod_two_pow, Nat.mod_mod, show (288230371923853311 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 26 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]; omega

theorem or_fc2 (x : Nat) :
    (x % 2 ^ 32 ||| 18158513701785698304 % 2 ^ 64) % 2 ^ 32 = 0xfc000000 + x % 2 ^ 26 := by
  rw [Nat.or_mod_two_pow, Nat.mod_mod, show (18158513701785698304 : Nat) % 2 ^ 64 % 2 ^ 32 = 0xfc000000 by decide,
    or_fc]

/-! ## 32-bit arithmetic and logic (results zero-extended) -/

/-- `add wd, wn, wm, lsr #sh`. -/
theorem r_add32lsr {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32 / 2 ^ sh) % 2 ^ 32 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, hd, hn,
      hk, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsh]
    have : (r k).toNat % 2 ^ 32 / 2 ^ sh ≤ (r k).toNat % 2 ^ 32 := Nat.div_le_self _ _
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `add wd, wn, wm, lsl #sh`. -/
theorem r_add32lsl {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64,
      w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32 * 2 ^ sh) % 2 ^ 32 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, hd, hn,
      hk, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `neg wd, wn` (`sub wd, wzr, wn`). -/
theorem r_neg32 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (2 ^ 32 - (r n).toNat % 2 ^ 32) % 2 ^ 32 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, if_true,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, BitVec.toNat_not, Nat.shiftLeft_eq]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `add wd, wn, #imm`. -/
theorem r_add32imm {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 + imm.toNat) % 2 ^ 32 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubImm]
    simp only [execAddSubImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    have := (r n).isLt; have := imm.isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `sub wd, wn, #imm`. -/
theorem r_sub32imm {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 + 2 ^ 32 - imm.toNat) % 2 ^ 32 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubImm]
    simp only [execAddSubImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, AddWithCarry32, if_true, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_not]
    have := (r n).isLt; have := imm.isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `and wd, wn, #0x3ffffff`. -/
theorem r_and32m26 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x03ffffff03ffffff#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 2 ^ 26 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [and_m26]

/-- `orr wd, wn, #0xfc000000`. -/
theorem r_orr32fc {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalImm .W32 .ORR (.gpr d) (.gpr n) 0xfc000000fc000000#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = 0xfc000000 + (r n).toNat % 2 ^ 26 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_or,
      BitVec.toNat_ofNat]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [or_fc2]

theorem sshr31 (x : BitVec 32) : x.sshiftRight 31 = if x.msb then BitVec.allOnes 32 else 0#32 := by
  ext i hi
  have hm : x[31] = x.msb := by simp [BitVec.msb_eq_getLsbD_last]
  by_cases h : x.msb
  · rw [if_pos h, BitVec.getElem_allOnes, BitVec.getElem_sshiftRight]
    split
    · have : i = 0 := by omega
      subst this; simpa [hm] using h
    · exact h
  · rw [if_neg h, BitVec.getElem_zero, BitVec.getElem_sshiftRight]
    split
    · have : i = 0 := by omega
      subst this; simpa [hm] using h
    · simpa using h

/-- `lsr wd, wn, #sh` (`ubfm wd, wn, #sh, #31`). -/
theorem r_lsr32 {d n : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.bitfield .W32 .UBFM (.gpr d) (.gpr n) sh 31))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 2 ^ 32 / 2 ^ sh →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_bitfield]
    simp only [execBitfield, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalBitfield, Nat.reduceMod, Nat.reduceAdd, beq_self_eq_true, Bool.and_self, if_true,
      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, Bool.true_and, Nat.mod_eq_of_lt hsh,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    try omega

/-- `asr wd, wn, #31` (`sbfm wd, wn, #31, #31`): all ones if bit 31 is set, else 0. -/
theorem r_asr32_31 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.bitfield .W32 .SBFM (.gpr d) (.gpr n) 31 31))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (if 2 ^ 31 ≤ (r n).toNat % 2 ^ 32 then 2 ^ 32 - 1 else 0) →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_bitfield]
    simp only [execBitfield, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalBitfield, Nat.reduceMod, Nat.reduceAdd, beq_self_eq_true, Bool.and_self, if_true,
      show (BitfieldOp.SBFM == BitfieldOp.UBFM) = false from rfl, Bool.false_and, if_false,
      show (BitfieldOp.SBFM == BitfieldOp.SBFM) = true from rfl, Bool.true_and, Bool.false_eq_true]
    rw [sshr31, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth]
    split <;> rename_i hc <;> simp only [decide_eq_true_eq, mm_a, mm_i, Nat.add_one_sub_one] at hc
    · rw [if_pos hc]; simp only [BitVec.toNat_setWidth, BitVec.toNat_allOnes]; decide
    · rw [if_neg hc]; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- `and wd, wn, wm`. -/
theorem r_and32 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalShift .W32 .AND (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 &&& (r k).toNat % 2 ^ 32) →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalShift]
    simp only [execLogicalShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalLogical, shiftVal, shift32, Nat.zero_mod, BitVec.shiftLeft_zero,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_and]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (Nat.mod_lt _ (by decide)))]

/-- `orr wd, wn, wm, lsl #sh`. -/
theorem r_orr32lsl {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 ||| (r k).toNat * 2 ^ sh % 2 ^ 32) →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalShift]
    simp only [execLogicalShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalLogical, shiftVal, shift32, Nat.mod_eq_of_lt hsh,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [Nat.or_mod_two_pow, Nat.mod_mod, Nat.mod_mod]
    congr 1
    rw [Nat.mod_mul_mod]

/-- Like `r_gen`, for an instruction that also sets the flags. -/
theorem r_genf {i : Instr} {d : BitVec 5} {val : BitVec 64} {ps' : PState} {E : Nat} {C : Bool}
    (hrun : s0.status = .Running) (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some i)
    (hex : execInstWithSvc (evalSvc (prog pl).svc) i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d val) sp ps' m v)
    (hv : val.toNat = E) (hc : ps'.c = C)
    (h : ∀ (w : BitVec 64) (q : PState), w.toNat = E → q.c = C →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp q m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (by rw [hex]; exact h val ps' hv hc)

/-- `adds wd, wn, wm`: the carry flag is the carry out of the 32-bit sum. -/
theorem r_adds32 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W32 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ (w : BitVec 64) (q : PState), w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32) % 2 ^ 32 →
      q.c = decide (2 ^ 32 ≤ (r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32) →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp q m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_genf (val := ?val) (ps' := ?ps') hrun hf ?hex ?hv ?hc h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState, evalAddSub, ↓reduceIte]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      Nat.zero_mod, BitVec.shiftLeft_zero,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega
  case hc =>
    simp only [shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false, if_true,
      Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.msb_eq_decide, ↓reduceIte]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    simp only [decide_eq_decide]
    omega

/-! ## 64-bit arithmetic -/

/-- `mov xd, xn` (`orr xd, xzr, xn`). -/
theorem r_mov64 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_logicalShift]
  simp [State.readReg, State.writeReg, hd, hn, evalLogical, shiftVal, shift64]

/-- `mov xd, sp` (`add xd, sp, #0`). -/
theorem r_movSp {d : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) .sp 0#12 false))
    (hd : d ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d sp) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp [State.readReg, State.writeReg, hd, evalAddSub, AddWithCarry64]

/-- `add xd, xn, #imm`. -/
theorem r_addImm64 {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d (r n + BitVec.ofNat 64 imm.toNat)) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp only [execAddSubImm, State.readReg, State.writeReg, mkS_readGpr, hd, hn, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `add xd, xn, xm` (addresses: the result as a `BitVec` sum). -/
theorem r_add64 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC, shiftVal, shift64]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `add xd, xn, xm, lsr #sh` (numbers). -/
theorem r_add64lsr {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR sh))
    (hsh : sh < 64 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat / 2 ^ sh) % 2 ^ 64 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift64, AddWithCarry64, Bool.false_eq_true, if_false,
      Nat.mod_eq_of_lt hsh, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := (r n).isLt; have := (r k).isLt
    have : (r k).toNat / 2 ^ sh ≤ (r k).toNat := Nat.div_le_self _ _
    omega

/-- `add xd, xn, xm` (numbers). -/
theorem r_add64n {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat) % 2 ^ 64 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q :=
  r_add64 hrun hf hd hn hk (h _ (by rw [BitVec.toNat_add]))

/-- `adc xd, xn, xm`. -/
theorem r_adc64 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr k)))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat + (if ps.c then 1 else 0)) % 2 ^ 64 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubCarry]
    simp only [execAddSubCarry, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk, if_false,
      mkS_writeGpr, mkS_advancePC, mkS_pstate]
    rfl
  case hv =>
    simp only [evalAddSub, AddWithCarry64, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (r n).isLt; have := (r k).isLt
    cases ps.c <;> simp <;> omega

/-- `and xd, xn, #0x3f`. -/
theorem r_and64_3f {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.logicalImm .W64 .AND (.gpr d) (.gpr n) 0x3f#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 64 →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (0x3f : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- `lsr xd, xn, #sh` (`ubfm xd, xn, #sh, #63`). -/
theorem r_lsr64 {d n : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.bitfield .W64 .UBFM (.gpr d) (.gpr n) sh 63))
    (hsh : sh < 64 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat / 2 ^ sh →
      Run pl (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_bitfield]
    simp only [execBitfield, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalBitfield, Nat.reduceMod, Nat.reduceAdd, beq_self_eq_true, Bool.and_self, if_true,
      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, Bool.true_and, Nat.mod_eq_of_lt hsh,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## Control flow -/

theorem r_cbz_t {n : BitVec 5} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.cbz .W64 false (.gpr n) off))
    (hn : n ≠ 31#5 := by decide) (hz : r n = 0#64)
    (h : Run pl (mkS s0 (pc + off) r sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cbz]; simp [State.readReg, hn, hz]

theorem r_cbz_f {n : BitVec 5} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.cbz .W64 false (.gpr n) off))
    (hn : n ≠ 31#5 := by decide) (hz : r n ≠ 0#64)
    (h : Run pl (mkS s0 (pc + 4#64) r sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cbz]; simp [State.readReg, hn, hz]

theorem r_ret {n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc = some (.ret (.gpr n)))
    (hn : n ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (r n) r sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_ret]; simp [hn]

end

end Poly1305BoringsslV2.GoalCall
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalCall

open Arm64 Arm64.Obj

/-! ## Lists -/

theorem splice_twice {L K1 K2 : List (BitVec 8)} {i : Nat} (hi : i + K1.length + K2.length ≤ L.length) :
    (L.take i ++ K1 ++ L.drop (i + K1.length)).take (i + K1.length) ++ K2 ++
      (L.take i ++ K1 ++ L.drop (i + K1.length)).drop (i + K1.length + K2.length) =
    L.take i ++ K1 ++ K2 ++ L.drop (i + K1.length + K2.length) := by
  have hP : (L.take i).length = i := by simp; omega
  generalize L.take i = P at hP ⊢
  subst hP
  simp only [List.append_assoc, List.take_append, List.drop_append, List.length_append, List.drop_drop]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (l := P) (by omega),
    List.drop_of_length_le (l := K1) (by omega),
    show P.length + K1.length + (P.length + K1.length + K2.length - P.length - K1.length) =
      P.length + K1.length + K2.length by omega]
  simp

theorem addr_add (A : BitVec 64) (i k : Nat) :
    A + BitVec.ofNat 64 i + BitVec.ofNat 64 k = A + BitVec.ofNat 64 (i + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem toNat_read32_ext (x : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x))).toNat = x.toNat := by
  have := x.isLt
  simp [BitVec.toNat_setWidth]; omega

section
variable {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `ldr xt, [xb, #off]` inside an owned list. -/
theorem r_ldr64L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldr .W64 .X64 false (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = Poly1305Boringssl.leBytesToNum ((L.drop i).take 8) →
      Run pl (mkS s0 (pc + 4#64) (upd r t w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read64_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_ldr]
  simp only [execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, ht, mkS_advancePC]
  exact h _ e1

/-- `ldr wt, [xb, #off]` inside an owned list. -/
theorem r_ldr32L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 4 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = Poly1305Boringssl.u32At L i →
      Run pl (mkS s0 (pc + 4#64) (upd r t w) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read32_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_ldr]
  simp only [execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, ht, mkS_advancePC]
  exact h _ (by rw [toNat_read32_ext, e1])

/-- `ldp wt1, wt2, [xb, #off]` inside an owned list. -/
theorem r_ldp32L {t1 t2 b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldp .W32 false (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ w1 w2 : BitVec 64, w1.toNat = Poly1305Boringssl.u32At L i →
      w2.toNat = Poly1305Boringssl.u32At L (i + 4) →
      Run pl (mkS s0 (pc + 4#64) (upd (upd r t1 w1) t2 w2) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read32_at hs (i := i) (by omega)
  obtain ⟨e2, r2, -⟩ := sat_read32_at hs (i := i + 4) (by omega)
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1, r2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC,
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  exact h _ _ (by rw [toNat_read32_ext, e1]) (by rw [toNat_read32_ext, e2])

/-- `str wt, [xb, #off]` inside an owned list. -/
theorem r_str32L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.str .W32 (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 4 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 ((r t).setWidth 32) ++ L.drop (i + 4))) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ht, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC, BitVec.truncate_eq_setWidth]
  exact h _ (sat_write32_at hs hi _)

/-- `stp wt1, wt2, [xb, #off]` inside an owned list. -/
theorem r_stp32L {t1 t2 b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.stp .W32 (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 ((r t1).setWidth 32) ++ unpack32 ((r t2).setWidth 32) ++
        L.drop (i + 8))) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read32_at hs (i := i + 4) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC,
    BitVec.truncate_eq_setWidth, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  refine h _ ?_
  have s1 := sat_write32_at hs (i := i) (by omega) ((r t1).setWidth 32)
  have s2 := sat_write32_at s1 (i := i + 4) (by simp; omega) ((r t2).setWidth 32)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack32 ((r t1).setWidth 32))
    (K2 := unpack32 ((r t2).setWidth 32)) (by simp; omega)
  simp only [unpack32_length] at e
  rw [e] at s2
  exact s2

/-- `stp xt1, xt2, [sp, #off]` inside an owned list (the stack frame). -/
theorem r_stp64sp {t1 t2 : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.stp .W64 (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 (r t1) ++ unpack64 (r t2) ++ L.drop (i + 16))) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read64_at hs (i := i + 8) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, mkS_readGpr, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  refine h _ ?_
  have s1 := sat_write64_at hs (i := i) (by omega) (r t1)
  have s2 := sat_write64_at s1 (i := i + 8) (by simp; omega) (r t2)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack64 (r t1)) (K2 := unpack64 (r t2))
    (by simp; omega)
  simp only [unpack64_length] at e
  rw [e] at s2
  exact s2

/-- `stp xt1, xt2, [sp, #off]!` (pre-index: `sp := sp + off`) inside an owned list. -/
theorem r_stp64spPre {t1 t2 : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.stp .W64 (.gpr t1) (.gpr t2) (.PreIndex .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 (r t1) ++ unpack64 (r t2) ++ L.drop (i + 16))) ∗ F) →
      Run pl (mkS s0 (pc + 4#64) r (sp + off) ps m' v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read64_at hs (i := i + 8) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, mkS_readGpr, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC, mkS_writeSp,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  rw [ha] at h
  refine h _ ?_
  have s1 := sat_write64_at hs (i := i) (by omega) (r t1)
  have s2 := sat_write64_at s1 (i := i + 8) (by simp; omega) (r t2)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack64 (r t1)) (K2 := unpack64 (r t2))
    (by simp; omega)
  simp only [unpack64_length] at e
  rw [e] at s2
  exact s2


/-- `ldp xt1, xt2, [sp, #off]` from bytes known to be `unpack64 v1 ++ unpack64 v2`. -/
theorem r_ldp64sp {t1 t2 : BitVec 5} {off A v1 v2 : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldp .W64 false (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hv1 : (L.drop i).take 8 = unpack64 v1) (hv2 : (L.drop (i + 8)).take 8 = unpack64 v2)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd (upd r t1 v1) t2 v2) sp ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := sat_read64_unpack_at hs (i := i) (by omega) hv1
  obtain ⟨e2, r2⟩ := sat_read64_unpack_at hs (i := i + 8) (by omega) hv2
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, ha, r1, r2, e1, e2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC]
  exact h

/-- `ldp xt1, xt2, [sp], #off` (post-index: `sp := sp + off`). -/
theorem r_ldp64spPost {t1 t2 : BitVec 5} {off A v1 v2 : BitVec 64} {L : List (BitVec 8)}
    {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl).CodeLoaded m → (prog pl).fetchMem m pc =
      some (.ldp .W64 false (.gpr t1) (.gpr t2) (.PostIndex .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hv1 : (L.drop i).take 8 = unpack64 v1) (hv2 : (L.drop (i + 8)).take 8 = unpack64 v2)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : Run pl (mkS s0 (pc + 4#64) (upd (upd r t1 v1) t2 v2) (sp + off) ps m v) Q) :
    Run pl (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := sat_read64_unpack_at hs (i := i) (by omega) hv1
  obtain ⟨e2, r2⟩ := sat_read64_unpack_at hs (i := i + 8) (by omega) hv2
  rw [← addr_add] at e2 r2
  rw [← ha] at e1 r1 e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, r1, r2, e1, e2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, mkS_writeSp, h1, h2, mkS_advancePC]
  exact h

end


end Poly1305BoringsslV2.GoalCall
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall

section
variable {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl) {m : Memory}
include hP

theorem f_832 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 832) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_836 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 836) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_840 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 840) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_844 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 844) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_848 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 848) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x000000000000003f#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_852 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 852) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_856 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 856) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_860 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 860) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000048#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_864 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 864) =
    some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_868 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 868) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x14#5) 0x038#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_872 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 872) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_880 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 880) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_884 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 884) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_888 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 888) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000034#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_892 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 892) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_896 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 896) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_900 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 900) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_904 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 904) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_908 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 908) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_912 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 912) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_916 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 916) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_920 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 920) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_924 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 924) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0c#5) 26 31) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_928 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 928) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0c#5) 0xfc000000fc000000#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_932 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 932) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 2) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_936 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 936) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_940 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 940) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x08#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_944 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 944) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_948 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 948) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) 0x005#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_952 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 952) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_956 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 956) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_960 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 960) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_964 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 964) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_968 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 968) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x11#5) 31 31) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_972 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 972) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.SBFM) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x11#5) 31 31) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_976 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 976) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) 0x001#12 false) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_980 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 980) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_984 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 984) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_988 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 988) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x00#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_992 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 992) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_996 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 996) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1000 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1000) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1004 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1004) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1008 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1008) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1012 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1012) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1016 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1016) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1020 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1020) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1024 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1024) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1028 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1028) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1032 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1032) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) 12 31) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1036 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1036) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000050#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1040 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1040) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1044 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1044) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x08#5) 6 31) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1048 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1048) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1052 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1052) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000058#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1056 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1056) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 26) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1060 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1060) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 14) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1064 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1064) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 20) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1068 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1068) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1072 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1072) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1076 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1076) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1080 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1080) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1084 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1084) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) 18 31) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1088 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1088) =
    some (Arm64.Instr.addSubCarry (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x01#5)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1092 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1092) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1096 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1096) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1100 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1100) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSR) 32) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1104 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1104) =
    some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000034#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1108 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1108) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 8) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1112 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1112) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000000#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1116 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1116) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) 32 63) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1120 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1120) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1124 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1124) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1128 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1128) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000008#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1132 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1132) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1136 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1136) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_1140 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 1140) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fun hCL => fetch_at hP ⟨⟨by decide, by decide⟩, by rfl, by rfl⟩ hCL

theorem f_876 : (prog pl).CodeLoaded m → (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 876) =
    some (.bl (pl.base + BitVec.ofNat 64 364 - (pl.base + BitVec.ofNat 64 876))) :=
  fun hCL => fetch_bl_block hP (Or.inr (Or.inr rfl)) hCL

end

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

theorem or_add_lo {a b k : Nat} (ha : a < 2 ^ k) (hk : k ≤ 32) :
    (a ||| b * 2 ^ k % 2 ^ 32) = a + b * 2 ^ k % 2 ^ 32 := by
  have e : b * 2 ^ k % 2 ^ 32 = (b % 2 ^ (32 - k)) <<< k := by
    rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 32 = 2 ^ (32 - k) * 2 ^ k by
      rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right]
  rw [e, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt ha]
  omega

theorem and_ones_l {x : Nat} (hx : x < 2 ^ 32) : (2 ^ 32 - 1) &&& x = x := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem and_ones_r {x : Nat} (hx : x < 2 ^ 32) : x &&& (2 ^ 32 - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

theorem and_m26_l (x : Nat) : (2 ^ 26 - 1) &&& x = x % 2 ^ 26 := by
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

set_option maxHeartbeats 4000000 in
/-- The select stage: `h` or `h - p` limb by limb. -/
theorem fin_select (x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    x32 x33 x34 x35 x37 x39 x43 x48 : Nat)
    (b6 : x6 < 2 ^ 26) (b7 : x7 < 2 ^ 32) (b8 : x8 < 2 ^ 26) (b13 : x13 < 2 ^ 26) (b14 : x14 < 2 ^ 26)
    (e15 : x15 = x13 + 5)
    (e16 : x16 = x14 + x15 / 2 ^ 26)
    (e17 : x17 = x6 + x16 / 2 ^ 26)
    (e18 : x18 = x8 + x17 / 2 ^ 26)
    (e19 : x19 = (2 ^ 32 - 2 ^ 26 + x7 % 2 ^ 26 + x18 / 2 ^ 26) % 2 ^ 32)
    (h20 : x20 = x19 % 2 ^ 32 / 2 ^ 31)
    (h21 : x21 = if 2 ^ 31 ≤ x19 % 2 ^ 32 then 2 ^ 32 - 1 else 0)
    (h22 : x22 = (x20 % 2 ^ 32 + 2 ^ 32 - 1) % 2 ^ 32)
    (h23 : x23 = (x21 % 2 ^ 32 &&& x14 % 2 ^ 32))
    (h24 : x24 = (x21 % 2 ^ 32 &&& x6 % 2 ^ 32))
    (h25 : x25 = x22 % 2 ^ 26)
    (h26 : x26 = (x21 % 2 ^ 32 &&& x13 % 2 ^ 32))
    (h27 : x27 = (x21 % 2 ^ 32 &&& x8 % 2 ^ 32))
    (h28 : x28 = (x25 % 2 ^ 32 &&& x16 % 2 ^ 32))
    (h29 : x29 = (x25 % 2 ^ 32 &&& x17 % 2 ^ 32))
    (h30 : x30 = (x25 % 2 ^ 32 &&& x15 % 2 ^ 32))
    (h31 : x31 = (x25 % 2 ^ 32 &&& x18 % 2 ^ 32))
    (h32 : x32 = (x24 % 2 ^ 32 ||| x29 * 2 ^ 0 % 2 ^ 32))
    (h33 : x33 = (x23 % 2 ^ 32 ||| x28 * 2 ^ 0 % 2 ^ 32))
    (h34 : x34 = (x7 % 2 ^ 32 &&& x21 % 2 ^ 32))
    (h35 : x35 = (x26 % 2 ^ 32 ||| x30 * 2 ^ 0 % 2 ^ 32))
    (h37 : x37 = (x27 % 2 ^ 32 ||| x31 * 2 ^ 0 % 2 ^ 32))
    (h39 : x39 = (x22 % 2 ^ 32 &&& x19 % 2 ^ 32))
    (h43 : x43 = x34 % 2 ^ 26)
    (h48 : x48 = (x39 % 2 ^ 32 ||| x43 * 2 ^ 0 % 2 ^ 32)) :
    x35 < 2 ^ 26 ∧ x33 < 2 ^ 26 ∧ x32 < 2 ^ 26 ∧ x37 < 2 ^ 26 ∧ x48 < 2 ^ 26 ∧
    x35 + 2 ^ 26 * x33 + 2 ^ 52 * x32 + 2 ^ 78 * x37 + 2 ^ 104 * x48 =
      (x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26)) % (2 ^ 130 - 5) := by
  simp only [Nat.pow_zero, Nat.mul_one] at h32 h33 h35 h37 h48
  have m : ∀ x : Nat, x < 2 ^ 26 → x % 2 ^ 32 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  rw [m _ b14] at h23; rw [m _ b6] at h24; rw [m _ b13] at h26; rw [m _ b8] at h27
  rw [Nat.mod_eq_of_lt b7] at h34
  have hg : x13 + 5 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) =
      x15 % 2 ^ 26 + 2 ^ 26 * (x16 % 2 ^ 26) + 2 ^ 52 * (x17 % 2 ^ 26) + 2 ^ 78 * (x18 % 2 ^ 26) +
        2 ^ 104 * (x7 % 2 ^ 26 + x18 / 2 ^ 26) := by
    clear * - e15 e16 e17 e18; omega
  by_cases hs : 2 ^ 31 ≤ x19 % 2 ^ 32
  · -- h is below p: keep h
    have hx21 : x21 = 2 ^ 32 - 1 := by rw [h21, if_pos hs]
    have hx20 : x20 = 1 := by clear * - h20 hs; omega
    have hx22 : x22 = 0 := by rw [h22, hx20]; rfl
    have hx25 : x25 = 0 := by rw [h25, hx22]; rfl
    rw [hx21, show (2 ^ 32 - 1) % 2 ^ 32 = 2 ^ 32 - 1 from rfl] at h23 h24 h26 h27 h34
    rw [and_ones_l (by omega)] at h23 h24 h26 h27
    rw [and_ones_r b7] at h34
    rw [hx25, Nat.zero_mod, Nat.zero_and] at h28 h29 h30 h31
    rw [hx22, Nat.zero_mod, Nat.zero_and] at h39
    rw [h28, Nat.zero_mod, Nat.or_zero, h23, m _ b14] at h33
    rw [h29, Nat.zero_mod, Nat.or_zero, h24, m _ b6] at h32
    rw [h30, Nat.zero_mod, Nat.or_zero, h26, m _ b13] at h35
    rw [h31, Nat.zero_mod, Nat.or_zero, h27, m _ b8] at h37
    rw [h39, Nat.zero_mod, Nat.zero_or, h43, h34] at h48
    have h48' : x48 = x7 % 2 ^ 26 := by rw [h48]; omega
    rw [h33, h32, h35, h37, h48']
    clear * - hs e15 e16 e17 e18 e19 b6 b7 b8 b13 b14 hg
    refine ⟨b13, b14, b6, b8, by omega, ?_⟩
    have hlt : x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) < 2 ^ 130 - 5 := by
      omega
    rw [Nat.mod_eq_of_lt hlt]
  · -- h is at least p: take g = h - p
    have hx21 : x21 = 0 := by rw [h21, if_neg hs]
    have hx20 : x20 = 0 := by clear * - h20 hs; omega
    have hx22 : x22 = 2 ^ 32 - 1 := by rw [h22, hx20]; rfl
    have hx25 : x25 = 2 ^ 26 - 1 := by rw [h25, hx22]; rfl
    rw [hx21, Nat.zero_mod, Nat.zero_and] at h23 h24 h26 h27
    rw [hx21, Nat.zero_mod, Nat.and_zero] at h34
    rw [hx25, show (2 ^ 26 - 1) % 2 ^ 32 = 2 ^ 26 - 1 from rfl, and_m26_l] at h28 h29 h30 h31
    rw [hx22, show (2 ^ 32 - 1) % 2 ^ 32 = 2 ^ 32 - 1 from rfl, and_ones_l (Nat.mod_lt _ (by decide))] at h39
    rw [h23, Nat.zero_mod, Nat.zero_or, h28] at h33
    rw [h24, Nat.zero_mod, Nat.zero_or, h29] at h32
    rw [h26, Nat.zero_mod, Nat.zero_or, h30] at h35
    rw [h27, Nat.zero_mod, Nat.zero_or, h31] at h37
    rw [h43, h34, Nat.zero_mod, Nat.zero_mod, Nat.or_zero, h39] at h48
    rw [h33, h32, h35, h37, h48]
    clear * - hs e15 e16 e17 e18 e19 b6 b7 b8 b13 b14 hg
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    have hge : 2 ^ 130 - 5 ≤ x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) := by
      omega
    have hlt : x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26) < 2 * (2 ^ 130 - 5) := by
      omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxHeartbeats 4000000 in
/-- The packing stage: limbs to 32-bit words, plus the key with carries. -/
theorem fin_pack (s0 s1 s2 s3 s4 K0 K1 K2 K3 x36 x38 x40 x41 x42 x44 x45 x46 x47 x49 x50 x51 x52 x53 : Nat)
    (C : Bool) (b0 : s0 < 2 ^ 26) (b1 : s1 < 2 ^ 26) (b2 : s2 < 2 ^ 26) (b3 : s3 < 2 ^ 26)
    (b4 : s4 < 2 ^ 26) (bK0 : K0 < 2 ^ 32) (bK1 : K1 < 2 ^ 32) (bK2 : K2 < 2 ^ 32) (bK3 : K3 < 2 ^ 32)
    (h36 : x36 = s2 / 2 ^ 12) (h38 : x38 = s1 / 2 ^ 6)
    (h40 : x40 = s0 + s1 * 2 ^ 26 % 2 ^ 32)
    (h41 : x41 = x36 + s3 * 2 ^ 14 % 2 ^ 32)
    (h42 : x42 = x38 + s2 * 2 ^ 20 % 2 ^ 32)
    (h44 : x44 = (x40 % 2 ^ 32 + K0 % 2 ^ 32) % 2 ^ 32)
    (hC : C = decide (2 ^ 32 ≤ x40 % 2 ^ 32 + K0 % 2 ^ 32))
    (h45 : x45 = (x41 + K2) % 2 ^ 64)
    (h46 : x46 = s3 / 2 ^ 18)
    (h47 : x47 = (x42 + K1 + (if C then 1 else 0)) % 2 ^ 64)
    (h49 : x49 = (x45 + x47 / 2 ^ 32) % 2 ^ 64)
    (h50 : x50 = x46 + s4 * 2 ^ 8 % 2 ^ 32)
    (h51 : x51 = x49 / 2 ^ 32)
    (h52 : x52 = (x50 % 2 ^ 32 + K3 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h53 : x53 = (x52 % 2 ^ 32 + x51 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    let N := s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4 +
      (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3)
    x44 % 2 ^ 32 = N % 2 ^ 32 ∧ x47 % 2 ^ 32 = N / 2 ^ 32 % 2 ^ 32 ∧
      x49 % 2 ^ 32 = N / 2 ^ 64 % 2 ^ 32 ∧ x53 % 2 ^ 32 = N / 2 ^ 96 % 2 ^ 32 := by
  intro N
  have c : (if C then 1 else 0) = (s0 + s1 * 2 ^ 26 % 2 ^ 32 + K0) / 2 ^ 32 := by
    rw [hC, h40]; split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
  rw [c, ← h40] at h47
  -- words of the packed value
  have w0 : s0 + s1 * 2 ^ 26 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) % 2 ^ 32 := by
    omega
  have w1 : x38 + s2 * 2 ^ 20 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 32 % 2 ^ 32 := by
    omega
  have w2 : x36 + s3 * 2 ^ 14 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 64 % 2 ^ 32 := by
    omega
  have w3 : x46 + s4 * 2 ^ 8 % 2 ^ 32 = (s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4) / 2 ^ 96 % 2 ^ 32 := by
    omega
  rw [← h40] at w0
  rw [← h42] at w1
  rw [← h41] at w2
  rw [← h50] at w3
  obtain ⟨S, hSdef⟩ : ∃ S, S = s0 + 2 ^ 26 * s1 + 2 ^ 52 * s2 + 2 ^ 78 * s3 + 2 ^ 104 * s4 := ⟨_, rfl⟩
  rw [← hSdef] at w0 w1 w2 w3
  simp only [N]
  rw [← hSdef]
  have bx40 : x40 < 2 ^ 32 := by omega
  have bx41 : x41 < 2 ^ 32 := by omega
  have bx42 : x42 < 2 ^ 32 := by omega
  have bx50 : x50 < 2 ^ 32 := by omega
  rw [← h40] at c
  clear h36 h38 h40 h41 h42 h46 h50 hC c b0 b1 b2 b3 b4 hSdef
  have hS : S = x40 + 2 ^ 32 * x42 + 2 ^ 64 * x41 + 2 ^ 96 * x50 + 2 ^ 128 * (S / 2 ^ 128) := by
    clear * - w0 w1 w2 w3; omega
  have e47 : x47 = x42 + K1 + (x40 + K0) / 2 ^ 32 := by clear * - h47 bx42 bK1 bx40 bK0; omega
  have e45 : x45 = x41 + K2 := by clear * - h45 bx41 bK2; omega
  have e49 : x49 = x41 + K2 + x47 / 2 ^ 32 := by clear * - h49 e45 e47 bx41 bK2 bx42 bK1 bx40 bK0; omega
  have hN : S + (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3) = x44 % 2 ^ 32 + 2 ^ 32 * (x47 % 2 ^ 32) + 2 ^ 64 * (x49 % 2 ^ 32) + 2 ^ 96 * (x53 % 2 ^ 32) +
      2 ^ 128 * (S / 2 ^ 128 + (x50 + K3 + x49 / 2 ^ 32) / 2 ^ 32) := by
    clear * - hS h44 e47 e49 h51 h52 h53 bx40 bx41 bx42 bx50 bK0 bK1 bK2 bK3
    omega
  rw [hN]
  have ba0 := Nat.mod_lt x44 (show 0 < 2 ^ 32 by decide)
  have ba1 := Nat.mod_lt x47 (show 0 < 2 ^ 32 by decide)
  have ba2 := Nat.mod_lt x49 (show 0 < 2 ^ 32 by decide)
  have ba3 := Nat.mod_lt x53 (show 0 < 2 ^ 32 by decide)
  generalize x44 % 2 ^ 32 = A0 at *
  generalize x47 % 2 ^ 32 = A1 at *
  generalize x49 % 2 ^ 32 = A2 at *
  generalize x53 % 2 ^ 32 = A3 at *
  generalize S / 2 ^ 128 + (x50 + K3 + x49 / 2 ^ 32) / 2 ^ 32 = Z
  clear * - ba0 ba1 ba2 ba3
  refine ⟨by omega, by omega, by omega, by omega⟩

set_option maxHeartbeats 4000000 in
/-- The straight-line part of `CRYPTO_poly1305_finish`. -/
theorem fin_math (H0 H1 H2 H3 H4 K0 K1 K2 K3 : Nat)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
      x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48
      x49 x50 x51 x52 x53 : Nat) (C : Bool)
    (bH0 : H0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (bH1 : H1 < 2 ^ 26) (bH2 : H2 < 2 ^ 26) (bH3 : H3 < 2 ^ 26)
    (bH4 : H4 < 2 ^ 26) (bK0 : K0 < 2 ^ 32) (bK1 : K1 < 2 ^ 32) (bK2 : K2 < 2 ^ 32) (bK3 : K3 < 2 ^ 32)
    (h1 : x1 = (H1 % 2 ^ 32 + H0 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h2 : x2 = H0 % 2 ^ 26)
    (h3 : x3 = (H2 % 2 ^ 32 + x1 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h4 : x4 = x1 % 2 ^ 26)
    (h5 : x5 = (H3 % 2 ^ 32 + x3 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h6 : x6 = x3 % 2 ^ 26)
    (h7 : x7 = (H4 % 2 ^ 32 + x5 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h8 : x8 = x5 % 2 ^ 26)
    (h9 : x9 = x7 % 2 ^ 32 / 2 ^ 26)
    (h10 : x10 = 0xfc000000 + x7 % 2 ^ 26)
    (h11 : x11 = (x9 % 2 ^ 32 + x9 % 2 ^ 32 * 2 ^ 2) % 2 ^ 32)
    (h12 : x12 = (x11 % 2 ^ 32 + x2 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h13 : x13 = x12 % 2 ^ 26)
    (h14 : x14 = (x4 % 2 ^ 32 + x12 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h15 : x15 = (x13 % 2 ^ 32 + 5) % 2 ^ 32)
    (h16 : x16 = (x14 % 2 ^ 32 + x15 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h17 : x17 = (x6 % 2 ^ 32 + x16 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h18 : x18 = (x8 % 2 ^ 32 + x17 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h19 : x19 = (x10 % 2 ^ 32 + x18 % 2 ^ 32 / 2 ^ 26) % 2 ^ 32)
    (h20 : x20 = x19 % 2 ^ 32 / 2 ^ 31)
    (h21 : x21 = if 2 ^ 31 ≤ x19 % 2 ^ 32 then 2 ^ 32 - 1 else 0)
    (h22 : x22 = (x20 % 2 ^ 32 + 2 ^ 32 - 1) % 2 ^ 32)
    (h23 : x23 = (x21 % 2 ^ 32 &&& x14 % 2 ^ 32))
    (h24 : x24 = (x21 % 2 ^ 32 &&& x6 % 2 ^ 32))
    (h25 : x25 = x22 % 2 ^ 26)
    (h26 : x26 = (x21 % 2 ^ 32 &&& x13 % 2 ^ 32))
    (h27 : x27 = (x21 % 2 ^ 32 &&& x8 % 2 ^ 32))
    (h28 : x28 = (x25 % 2 ^ 32 &&& x16 % 2 ^ 32))
    (h29 : x29 = (x25 % 2 ^ 32 &&& x17 % 2 ^ 32))
    (h30 : x30 = (x25 % 2 ^ 32 &&& x15 % 2 ^ 32))
    (h31 : x31 = (x25 % 2 ^ 32 &&& x18 % 2 ^ 32))
    (h32 : x32 = (x24 % 2 ^ 32 ||| x29 * 2 ^ 0 % 2 ^ 32))
    (h33 : x33 = (x23 % 2 ^ 32 ||| x28 * 2 ^ 0 % 2 ^ 32))
    (h34 : x34 = (x7 % 2 ^ 32 &&& x21 % 2 ^ 32))
    (h35 : x35 = (x26 % 2 ^ 32 ||| x30 * 2 ^ 0 % 2 ^ 32))
    (h36 : x36 = x32 % 2 ^ 32 / 2 ^ 12)
    (h37 : x37 = (x27 % 2 ^ 32 ||| x31 * 2 ^ 0 % 2 ^ 32))
    (h38 : x38 = x33 % 2 ^ 32 / 2 ^ 6)
    (h39 : x39 = (x22 % 2 ^ 32 &&& x19 % 2 ^ 32))
    (h40 : x40 = (x35 % 2 ^ 32 ||| x33 * 2 ^ 26 % 2 ^ 32))
    (h41 : x41 = (x36 % 2 ^ 32 ||| x37 * 2 ^ 14 % 2 ^ 32))
    (h42 : x42 = (x38 % 2 ^ 32 ||| x32 * 2 ^ 20 % 2 ^ 32))
    (h43 : x43 = x34 % 2 ^ 26)
    (h44 : x44 = (x40 % 2 ^ 32 + K0 % 2 ^ 32) % 2 ^ 32)
    (hC : C = decide (2 ^ 32 ≤ x40 % 2 ^ 32 + K0 % 2 ^ 32))
    (h45 : x45 = (x41 + K2) % 2 ^ 64)
    (h46 : x46 = x37 % 2 ^ 32 / 2 ^ 18)
    (h47 : x47 = (x42 + K1 + (if C then 1 else 0)) % 2 ^ 64)
    (h48 : x48 = (x39 % 2 ^ 32 ||| x43 * 2 ^ 0 % 2 ^ 32))
    (h49 : x49 = (x45 + x47 / 2 ^ 32) % 2 ^ 64)
    (h50 : x50 = (x46 % 2 ^ 32 ||| x48 * 2 ^ 8 % 2 ^ 32))
    (h51 : x51 = x49 / 2 ^ 32)
    (h52 : x52 = (x50 % 2 ^ 32 + K3 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (h53 : x53 = (x52 % 2 ^ 32 + x51 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    let N := (H0 + 2 ^ 26 * H1 + 2 ^ 52 * H2 + 2 ^ 78 * H3 + 2 ^ 104 * H4) % (2 ^ 130 - 5) +
      (K0 + 2 ^ 32 * K1 + 2 ^ 64 * K2 + 2 ^ 96 * K3)
    x44 % 2 ^ 32 = N % 2 ^ 32 ∧ x47 % 2 ^ 32 = N / 2 ^ 32 % 2 ^ 32 ∧
      x49 % 2 ^ 32 = N / 2 ^ 64 % 2 ^ 32 ∧ x53 % 2 ^ 32 = N / 2 ^ 96 % 2 ^ 32 := by
  intro N
  -- the carry chain, in plain arithmetic
  have e1 : x1 = H1 + H0 / 2 ^ 26 := by clear * - h1 bH0 bH1; omega
  have e3 : x3 = H2 + x1 / 2 ^ 26 := by clear * - h3 e1 bH0 bH1 bH2; omega
  have e5 : x5 = H3 + x3 / 2 ^ 26 := by clear * - h5 e3 e1 bH0 bH1 bH2 bH3; omega
  have e7 : x7 = H4 + x5 / 2 ^ 26 := by clear * - h7 e5 e3 e1 bH0 bH1 bH2 bH3 bH4; omega
  have b7 : x7 < 2 ^ 27 := by clear * - e7 e5 e3 e1 bH0 bH1 bH2 bH3 bH4; omega
  have e9 : x9 = x7 / 2 ^ 26 := by clear * - h9 b7; omega
  have e12 : x12 = 5 * x9 + x2 := by clear * - h11 h12 e9 b7 h2; omega
  have b4 : x4 < 2 ^ 6 ∨ x9 = 0 := by clear * - h4 e1 e3 e5 e7 e9 bH0 bH1 bH2 bH3 bH4; omega
  have b12 : x12 < 2 ^ 27 := by clear * - e12 e9 b7 h2; omega
  have b4' : x4 < 2 ^ 26 := by clear * - h4; omega
  have e14 : x14 = x4 + x12 / 2 ^ 26 := by
    clear * - h14 b12 b4'
    rw [Nat.mod_eq_of_lt (a := x12) (by omega), Nat.mod_eq_of_lt (a := x4) (by omega)] at h14
    omega
  have b14 : x14 < 2 ^ 26 := by clear * - e14 b4 e12 e9 b7 h2 h4; omega
  have e15 : x15 = x13 + 5 := by clear * - h15 h13; omega
  have e16 : x16 = x14 + x15 / 2 ^ 26 := by clear * - h16 e15 h13 b14; omega
  have e17 : x17 = x6 + x16 / 2 ^ 26 := by clear * - h17 e16 e15 h13 b14 h6; omega
  have e18 : x18 = x8 + x17 / 2 ^ 26 := by clear * - h18 e17 e16 e15 h13 b14 h6 h8; omega
  have e19 : x19 = (2 ^ 32 - 2 ^ 26 + x7 % 2 ^ 26 + x18 / 2 ^ 26) % 2 ^ 32 := by
    clear * - h19 h10 e18 e17 e16 e15 h13 b14 h6 h8; omega
  -- the value after the carry chain
  have hval : (x13 + 2 ^ 26 * x14 + 2 ^ 52 * x6 + 2 ^ 78 * x8 + 2 ^ 104 * (x7 % 2 ^ 26)) % (2 ^ 130 - 5) =
      (H0 + 2 ^ 26 * H1 + 2 ^ 52 * H2 + 2 ^ 78 * H3 + 2 ^ 104 * H4) % (2 ^ 130 - 5) := by
    clear * - e1 e3 e5 e7 e9 e12 e14 h13 h2 h4 h6 h8 bH0 bH1 bH2 bH3 bH4; omega
  have b6 : x6 < 2 ^ 26 := by rw [h6]; exact Nat.mod_lt _ (by decide)
  have b8 : x8 < 2 ^ 26 := by rw [h8]; exact Nat.mod_lt _ (by decide)
  have b13 : x13 < 2 ^ 26 := by rw [h13]; exact Nat.mod_lt _ (by decide)
  obtain ⟨s0b, s1b, s2b, s3b, s4b, hsel⟩ := fin_select x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21
    x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x37 x39 x43 x48 b6 (by omega) b8 b13 b14
    e15 e16 e17 e18 e19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h37 h39 h43 h48
  have m : ∀ x : Nat, x < 2 ^ 26 → x % 2 ^ 32 = x := fun x hx => Nat.mod_eq_of_lt (by omega)
  rw [m _ s2b] at h36
  rw [m _ s1b] at h38
  rw [m _ s0b, or_add_lo s0b (by decide)] at h40
  have b36 : x36 < 2 ^ 14 := by rw [h36]; omega
  have b38 : x38 < 2 ^ 20 := by rw [h38]; omega
  rw [m _ s3b] at h46
  have b46 : x46 < 2 ^ 8 := by rw [h46]; omega
  rw [Nat.mod_eq_of_lt (a := x36) (by omega), or_add_lo b36 (by decide)] at h41
  rw [Nat.mod_eq_of_lt (a := x38) (by omega), or_add_lo b38 (by decide)] at h42
  rw [Nat.mod_eq_of_lt (a := x46) (by omega), or_add_lo b46 (by decide)] at h50
  have P := fin_pack x35 x33 x32 x37 x48 K0 K1 K2 K3 x36 x38 x40 x41 x42 x44 x45 x46 x47 x49 x50 x51
    x52 x53 C s0b s1b s2b s3b s4b bK0 bK1 bK2 bK3 h36 h38 h40 h41 h42 h44 hC h45 h46 h47 h49 h50 h51
    h52 h53
  simp only at P
  rw [hsel, hval] at P
  exact P

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305Boringssl

theorem pc_step (b : BitVec 64) (k : Nat) : b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  addr_add b k 4

theorem u32At_drop (L : List (BitVec 8)) (off k : Nat) : u32At (L.drop off) k = u32At L (off + k) := by
  simp [u32At, List.drop_drop, Nat.add_comm]

theorem u32At_lt (L : List (BitVec 8)) (k : Nat) : u32At L k < 2 ^ 32 := by
  unfold u32At
  generalize (L.drop k) = X
  have : ∀ Y : List (BitVec 8), leBytesToNum Y < 256 ^ Y.length := by
    intro Y; induction Y with
    | nil => simp [leBytesToNum]
    | cons y Y ih =>
      simp only [leBytesToNum, List.foldr_cons, List.length_cons] at ih ⊢
      have := y.isLt
      rw [Nat.pow_succ]; nlinarith
  have h := this (X.take 4)
  have hl : (X.take 4).length ≤ 4 := by simp
  calc leBytesToNum (X.take 4) < 256 ^ (X.take 4).length := h
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
    _ = 2 ^ 32 := by norm_num

theorem le16 (X : List (BitVec 8)) (h : 16 ≤ X.length) :
    leBytesToNum (X.take 16) = u32At X 0 + 2 ^ 32 * u32At X 4 + 2 ^ 64 * u32At X 8 + 2 ^ 96 * u32At X 12 := by
  match X, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest, _ =>
    simp only [u32At, leBytesToNum, List.take, List.drop, List.foldr]
    ring

theorem unpack32_bytes (w : BitVec 32) (N : Nat) (k : Nat) (hw : w.toNat = N / 2 ^ (32 * k) % 2 ^ 32) :
    unpack32 w = [BitVec.ofNat 8 (N / 256 ^ (4 * k)), BitVec.ofNat 8 (N / 256 ^ (4 * k + 1)),
      BitVec.ofNat 8 (N / 256 ^ (4 * k + 2)), BitVec.ofNat 8 (N / 256 ^ (4 * k + 3))] := by
  simp only [unpack32, List.cons.injEq, and_true]
  have p0 : (256 : Nat) ^ (4 * k) = 2 ^ (32 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, ← Nat.mul_assoc]
  have p1 : (256 : Nat) ^ (4 * k + 1) = 2 ^ (32 * k) * 2 ^ 8 := by rw [Nat.pow_succ, p0]; norm_num
  have p2 : (256 : Nat) ^ (4 * k + 2) = 2 ^ (32 * k) * 2 ^ 16 := by
    rw [show 4 * k + 2 = 4 * k + 1 + 1 from rfl, Nat.pow_succ, p1, Nat.mul_assoc]; norm_num
  have p3 : (256 : Nat) ^ (4 * k + 3) = 2 ^ (32 * k) * 2 ^ 24 := by
    rw [show 4 * k + 3 = 4 * k + 2 + 1 from rfl, Nat.pow_succ, p2, Nat.mul_assoc]; norm_num
  rw [p0, p1, p2, p3]
  generalize hP : 2 ^ (32 * k) = P at hw
  have hPpos : 0 < P := by rw [← hP]; exact Nat.pos_of_ne_zero (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, hw] <;>
    (try simp only [← Nat.div_div_eq_div_mul]) <;> omega

theorem words_to_bytes (w0 w1 w2 w3 : BitVec 32) (N : Nat) (h0 : w0.toNat = N % 2 ^ 32)
    (h1 : w1.toNat = N / 2 ^ 32 % 2 ^ 32) (h2 : w2.toNat = N / 2 ^ 64 % 2 ^ 32)
    (h3 : w3.toNat = N / 2 ^ 96 % 2 ^ 32) :
    unpack32 w0 ++ unpack32 w1 ++ unpack32 w2 ++ unpack32 w3 = numTo16LeBytes N := by
  rw [unpack32_bytes w0 N 0 (by simpa using h0), unpack32_bytes w1 N 1 (by simpa using h1),
    unpack32_bytes w2 N 2 (by simpa using h2), unpack32_bytes w3 N 3 (by simpa using h3)]
  simp [numTo16LeBytes, List.range_succ]

theorem upd_out (r : BitVec 5 → BitVec 64) (i : BitVec 5) (v : BitVec 64) {k : BitVec 5}
    (hk1 : 21 ≤ k.toNat) (hk2 : k.toNat < 29) (hi : i.toNat < 21 ∨ 29 ≤ i.toNat) :
    upd r i v k = r k := by
  rw [upd_apply, if_neg]
  intro e; subst e; omega

theorem sat_name {m : Memory} {A : BitVec 64} {L : List (BitVec 8)} {R : SepProp}
    (h : m ⊨ (A ↦ₛ L) ∗ R) : ∃ L', L' = L ∧ m ⊨ (A ↦ₛ L') ∗ R := ⟨L, rfl, h⟩

theorem rot12 {m : Memory} {X Y R : SepProp} (h : m ⊨ X ∗ Y ∗ R) : m ⊨ Y ∗ X ∗ R :=
  Satisfies.of_eq h

theorem rot13 {m : Memory} {X Y Z R : SepProp} (h : m ⊨ X ∗ Y ∗ Z ∗ R) : m ⊨ Z ∗ X ∗ Y ∗ R :=
  Satisfies.of_eq h

theorem rot13' {m : Memory} {X Y Z R : SepProp} (h : m ⊨ Z ∗ X ∗ Y ∗ R) : m ⊨ X ∗ Y ∗ Z ∗ R :=
  Satisfies.of_eq h

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

open Poly1305Boringssl

theorem accumulate_append (R : Nat) : ∀ (n : Nat) (a : Nat) (m1 m2 : List (BitVec 8)),
    m1.length = 16 * n →
    accumulate R a (m1 ++ m2) = accumulate R (accumulate R a m1) m2
  | 0, a, m1, m2, h => by
    rw [List.length_eq_zero_iff.mp (show m1.length = 0 by omega)]; rfl
  | n + 1, a, m1, m2, h => by
    rw [Poly1305Boringssl.ProofV2.accumulate_long R a (m1 ++ m2) (by simp; omega),
      Poly1305Boringssl.ProofV2.accumulate_long R a m1 (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact accumulate_append R n _ (m1.drop 16) m2 (by simp; omega)

theorem accumulate_lt (R : Nat) : ∀ (n : Nat) (a : Nat) (L : List (BitVec 8)),
    L.length ≤ 16 * n → a < p1305 → accumulate R a L < p1305
  | 0, a, L, h, ha => by
    rw [List.length_eq_zero_iff.mp (show L.length = 0 by omega)]; exact ha
  | n + 1, a, L, h, ha => by
    by_cases h0 : L.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; exact ha
    by_cases h16 : L.length ≤ 16
    · rw [Poly1305Boringssl.ProofV2.accumulate_short R a L (by omega) h16]
      exact Nat.mod_lt _ (by unfold p1305; norm_num)
    · rw [Poly1305Boringssl.ProofV2.accumulate_long R a L (by omega)]
      exact accumulate_lt R n _ _ (by simp; omega) (Nat.mod_lt _ (by unfold p1305; norm_num))

theorem accumulate_zero_lt (R : Nat) (L : List (BitVec 8)) : accumulate R 0 L < p1305 :=
  accumulate_lt R L.length 0 L (by omega) (by unfold p1305; norm_num)

theorem u32At_append_left (X Y : List (BitVec 8)) (k : Nat) (h : k + 4 ≤ X.length) :
    u32At (X ++ Y) k = u32At X k := by
  unfold u32At
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem limbVal_hLimb_append (X Y : List (BitVec 8)) (h : X.length = 56) :
    limbVal (hLimb (X ++ Y)) = limbVal (hLimb X) := by
  simp only [limbVal, hLimb]
  rw [u32At_append_left _ _ _ (by omega), u32At_append_left _ _ _ (by omega),
    u32At_append_left _ _ _ (by omega), u32At_append_left _ _ _ (by omega),
    u32At_append_left _ _ _ (by omega)]

/-- The value `fin_tail` stores is the tag, for a state split as `A ++ B ++ CD` (`A` the bytes
before the aligned struct, `B` its first 56 bytes). -/
theorem mac_eq {A B CD m key : List (BitVec 8)} {off : Nat} (hA : A.length = off)
    (hB : B.length = 56)
    (hacc : limbVal (hLimb B) % p1305 =
      accumulate (clamp (leBytesToNum (key.take 16))) 0 m % p1305)
    (hkey : (CD.drop 24).take 16 = key.drop 16) (hk : key.length = 32) :
    numTo16LeBytes (limbVal (hLimb ((A ++ B ++ CD).drop off)) % p1305 +
      leBytesToNum ((((A ++ B ++ CD).drop off).drop 80).take 16)) = poly1305Mac m key := by
  have e1 : (A ++ B ++ CD).drop off = B ++ CD := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), ← hA, List.drop_length,
      List.nil_append]
  have e2 : (B ++ CD).drop 80 = CD.drop 24 := by
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hB]
  rw [e1, e2, limbVal_hLimb_append B CD hB, hacc, hkey,
    Nat.mod_eq_of_lt (accumulate_zero_lt _ _)]
  unfold poly1305Mac
  rw [List.take_of_length_le (l := key.drop 16) (by simp [hk])]

/-- The value `fin_tail` must store, in terms of the words of the state bytes. -/
theorem tail_value (L : List (BitVec 8)) (off : Nat) (hL : L.length = 512) (hoff : off < 64) :
    limbVal (hLimb (L.drop off)) % p1305 + leBytesToNum (((L.drop off).drop 80).take 16) =
      (u32At L (off + 36) + 2 ^ 26 * u32At L (off + 40) + 2 ^ 52 * u32At L (off + 44) +
        2 ^ 78 * u32At L (off + 48) + 2 ^ 104 * u32At L (off + 52)) % (2 ^ 130 - 5) +
      (u32At L (off + 80) + 2 ^ 32 * u32At L (off + 84) + 2 ^ 64 * u32At L (off + 88) +
        2 ^ 96 * u32At L (off + 92)) := by
  rw [le16 _ (by simp only [List.length_drop, hL]; omega)]
  simp only [limbVal, hLimb, p1305, u32At_drop]

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Poly1305BoringsslV2.GoalCall Poly1305Boringssl

theorem u32At_take' (L : List (BitVec 8)) (n off : Nat) (h : off + 4 ≤ n) :
    u32At (L.take n) off = u32At L off := by
  unfold u32At
  rw [List.drop_take, List.take_take, show min 4 (n - off) = 4 by omega]

theorem limbVal_hLimb_take (S : List (BitVec 8)) :
    limbVal (hLimb (S.take 56)) = limbVal (hLimb S) := by
  simp only [limbVal, hLimb]
  rw [u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega),
    u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega)]

theorem limbVal_rLimb_take (S : List (BitVec 8)) :
    limbVal (rLimb (S.take 56)) = limbVal (rLimb S) := by
  simp only [limbVal, rLimb]
  rw [u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega),
    u32At_take' _ _ _ (by omega), u32At_take' _ _ _ (by omega)]

theorem u32At_mid (A X Y : List (BitVec 8)) (k : Nat) (h : k + 4 ≤ X.length) :
    u32At (A ++ X ++ Y) (A.length + k) = u32At X k := by
  unfold u32At
  rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left, List.drop_append, List.take_append_of_le_length (by simp; omega)]

/-- The accumulator bounds of `fin_tail` from `StateOk` of the struct bytes `B` sitting at
`A.length` in `A ++ B ++ Y`. -/
theorem tail_bounds (A B Y : List (BitVec 8)) (off : Nat) (hA : A.length = off) (hok : StateOk B) :
    u32At (A ++ B ++ Y) (off + 36) < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧
    u32At (A ++ B ++ Y) (off + 40) < 2 ^ 26 ∧ u32At (A ++ B ++ Y) (off + 44) < 2 ^ 26 ∧
    u32At (A ++ B ++ Y) (off + 48) < 2 ^ 26 ∧ u32At (A ++ B ++ Y) (off + 52) < 2 ^ 26 := by
  obtain ⟨hl, -, -, -, -, -, -, h0, hi⟩ := hok
  subst hA
  rw [u32At_mid _ _ _ _ (by omega), u32At_mid _ _ _ _ (by omega), u32At_mid _ _ _ _ (by omega),
    u32At_mid _ _ _ _ (by omega), u32At_mid _ _ _ _ (by omega)]
  exact ⟨h0, hi 1 (by omega) (by omega), hi 2 (by omega) (by omega), hi 3 (by omega) (by omega),
    hi 4 (by omega) (by omega)⟩

/-- The 48-byte frame after the two pair stores of the prologue. -/
theorem frame_eq (T : List (BitVec 8)) (hT : T.length = 48) (u1 u2 u3 u4 : BitVec 64) :
    (T.take 16 ++ unpack64 u1 ++ unpack64 u2 ++ T.drop (16 + 16)).take 32 ++ unpack64 u3 ++
        unpack64 u4 ++ (T.take 16 ++ unpack64 u1 ++ unpack64 u2 ++ T.drop (16 + 16)).drop (32 + 16) =
      T.take 16 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4) := by
  have e1 : (T.take 16 ++ unpack64 u1 ++ unpack64 u2 ++ T.drop (16 + 16)).take 32 =
      T.take 16 ++ unpack64 u1 ++ unpack64 u2 := List.take_left' (by simp [hT])
  have e2 : (T.take 16 ++ unpack64 u1 ++ unpack64 u2 ++ T.drop (16 + 16)).drop (32 + 16) = [] :=
    List.drop_of_length_le (by simp [hT])
  rw [e1, e2]
  simp only [List.append_assoc, List.append_nil]

theorem slots (T0 : List (BitVec 8)) (h : T0.length = 16) (u1 u2 u3 u4 : BitVec 64) :
    (T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).length = 48 ∧
    ((T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).drop 16).take 8 = unpack64 u1 ∧
    ((T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).drop 24).take 8 = unpack64 u2 ∧
    ((T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).drop 32).take 8 = unpack64 u3 ∧
    ((T0 ++ (unpack64 u1 ++ unpack64 u2 ++ unpack64 u3 ++ unpack64 u4)).drop 40).take 8 = unpack64 u4 := by
  refine ⟨by simp [h], ?_, ?_, ?_, ?_⟩ <;>
    rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, h] <;> rfl

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305Boringssl

theorem mac_splice (mac : List (BitVec 8)) (hm : mac.length = 16) (A B C D : BitVec 32) :
    (mac.take 0 ++ unpack32 A ++ unpack32 B ++ mac.drop (0 + 8)).take 8 ++ unpack32 C ++ unpack32 D ++
      (mac.take 0 ++ unpack32 A ++ unpack32 B ++ mac.drop (0 + 8)).drop (8 + 8) =
    unpack32 A ++ unpack32 B ++ unpack32 C ++ unpack32 D := by
  have h8 : (mac.drop 8).length = 8 := by simp [hm]
  simp only [unpack32, List.take_zero, List.nil_append, Nat.zero_add, List.cons_append,
    List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons]
  rw [List.drop_drop, List.drop_of_length_le (by omega)]

set_option maxHeartbeats 8000000 in
theorem fin_tail {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {a o sp0 : BitVec 64} {off : Nat} {L mac T : List (BitVec 8)} {F : SepProp} {Q : State → Prop}
    {y19 y20 y29 y30 : BitVec 64}
    (hrun : s1.status = .Running)
    (hL : L.length = 512) (hoff : off < 64) (hmac : mac.length = 16) (hT : T.length = 48)
    (h20 : r 20#5 = a + BitVec.ofNat 64 off) (h19 : r 19#5 = o)
    (hal : (sp0 - 32#64) &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (a ↦ₛ L) ∗ (o ↦ₛ mac) ∗ ((sp0 - 48#64) ↦ₛ T) ∗ F)
    (hT29 : (T.drop 16).take 8 = unpack64 y29) (hT30 : (T.drop 24).take 8 = unpack64 y30)
    (hT20 : (T.drop 32).take 8 = unpack64 y20) (hT19 : (T.drop 40).take 8 = unpack64 y19)
    (hb0 : u32At L (off + 36) < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (hb1 : u32At L (off + 40) < 2 ^ 26)
    (hb2 : u32At L (off + 44) < 2 ^ 26) (hb3 : u32At L (off + 48) < 2 ^ 26)
    (hb4 : u32At L (off + 52) < 2 ^ 26)
    (hQ : ∀ (m' : Memory) (r' : BitVec 5 → BitVec 64) (ps' : PState) (L' : List (BitVec 8)),
      L'.length = 512 →
      (m' ⊨ (a ↦ₛ L') ∗ (o ↦ₛ numTo16LeBytes (limbVal (hLimb (L.drop off)) % p1305 +
          leBytesToNum (((L.drop off).drop 80).take 16))) ∗ ((sp0 - 48#64) ↦ₛ T) ∗ F) →
      r' 19#5 = y19 → r' 20#5 = y20 → r' 29#5 = y29 → r' 30#5 = y30 →
      (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r' k = r k) →
      Q (mkS s1 y30 r' sp0 ps' m' v)) :
    Run pl (mkS s1 (pl.base + BitVec.ofNat 64 880) r (sp0 - 32#64) ps m v) Q := by
  -- 880
  refine r_ldp32L hrun (f_880 hP) hs (i := off + 36) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun H0 H1 hH0 hH1 => ?_)
  rw [show off + 36 + 4 = off + 40 from by omega] at hH1
  -- 884
  rw [pc_step]
  refine r_ldp32L hrun (f_884 hP) hs (i := off + 44) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun H2 H3 hH2 hH3 => ?_)
  rw [show off + 44 + 4 = off + 48 from by omega] at hH3
  -- 888
  rw [pc_step]
  refine r_ldr32L hrun (f_888 hP) hs (i := off + 52) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun H4 hH4 => ?_)
  -- 892
  rw [pc_step]
  refine r_add32lsr hrun (f_892 hP) (h := fun x1 h1 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h1
  -- 896
  rw [pc_step]
  refine r_and32m26 hrun (f_896 hP) (h := fun x2 h2 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h2
  -- 900
  rw [pc_step]
  refine r_add32lsr hrun (f_900 hP) (h := fun x3 h3 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h3
  -- 904
  rw [pc_step]
  refine r_and32m26 hrun (f_904 hP) (h := fun x4 h4 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h4
  -- 908
  rw [pc_step]
  refine r_add32lsr hrun (f_908 hP) (h := fun x5 h5 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h5
  -- 912
  rw [pc_step]
  refine r_and32m26 hrun (f_912 hP) (h := fun x6 h6 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h6
  -- 916
  rw [pc_step]
  refine r_add32lsr hrun (f_916 hP) (h := fun x7 h7 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h7
  -- 920
  rw [pc_step]
  refine r_and32m26 hrun (f_920 hP) (h := fun x8 h8 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8
  -- 924
  rw [pc_step]
  refine r_lsr32 hrun (f_924 hP) (h := fun x9 h9 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h9
  -- 928
  rw [pc_step]
  refine r_orr32fc hrun (f_928 hP) (h := fun x10 h10 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h10
  -- 932
  rw [pc_step]
  refine r_add32lsl hrun (f_932 hP) (h := fun x11 h11 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h11
  -- 936
  rw [pc_step]
  refine r_add32lsl hrun (f_936 hP) (h := fun x12 h12 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h12
  -- 940
  rw [pc_step]
  refine r_and32m26 hrun (f_940 hP) (h := fun x13 h13 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h13
  -- 944
  rw [pc_step]
  refine r_add32lsr hrun (f_944 hP) (h := fun x14 h14 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h14
  -- 948
  rw [pc_step]
  refine r_add32imm hrun (f_948 hP) (h := fun x15 h15 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h15
  -- 952
  rw [pc_step]
  refine r_add32lsr hrun (f_952 hP) (h := fun x16 h16 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h16
  -- 956
  rw [pc_step]
  refine r_add32lsr hrun (f_956 hP) (h := fun x17 h17 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h17
  -- 960
  rw [pc_step]
  refine r_add32lsr hrun (f_960 hP) (h := fun x18 h18 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h18
  -- 964
  rw [pc_step]
  refine r_add32lsr hrun (f_964 hP) (h := fun x19 h19v => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h19v
  -- 968
  rw [pc_step]
  refine r_lsr32 hrun (f_968 hP) (h := fun x20 h20v => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h20v
  -- 972
  rw [pc_step]
  refine r_asr32_31 hrun (f_972 hP) (h := fun x21 h21 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h21
  -- 976
  rw [pc_step]
  refine r_sub32imm hrun (f_976 hP) (h := fun x22 h22 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h22
  -- 980
  rw [pc_step]
  refine r_and32 hrun (f_980 hP) (h := fun x23 h23 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h23
  -- 984
  rw [pc_step]
  refine r_and32 hrun (f_984 hP) (h := fun x24 h24 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h24
  -- 988
  rw [pc_step]
  refine r_and32m26 hrun (f_988 hP) (h := fun x25 h25 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h25
  -- 992
  rw [pc_step]
  refine r_and32 hrun (f_992 hP) (h := fun x26 h26 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h26
  -- 996
  rw [pc_step]
  refine r_and32 hrun (f_996 hP) (h := fun x27 h27 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h27
  -- 1000
  rw [pc_step]
  refine r_and32 hrun (f_1000 hP) (h := fun x28 h28 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h28
  -- 1004
  rw [pc_step]
  refine r_and32 hrun (f_1004 hP) (h := fun x29 h29 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h29
  -- 1008
  rw [pc_step]
  refine r_and32 hrun (f_1008 hP) (h := fun x30 h30 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h30
  -- 1012
  rw [pc_step]
  refine r_and32 hrun (f_1012 hP) (h := fun x31 h31 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h31
  -- 1016
  rw [pc_step]
  refine r_orr32lsl hrun (f_1016 hP) (h := fun x32 h32 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h32
  -- 1020
  rw [pc_step]
  refine r_orr32lsl hrun (f_1020 hP) (h := fun x33 h33 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h33
  -- 1024
  rw [pc_step]
  refine r_and32 hrun (f_1024 hP) (h := fun x34 h34 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h34
  -- 1028
  rw [pc_step]
  refine r_orr32lsl hrun (f_1028 hP) (h := fun x35 h35 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h35
  -- 1032
  rw [pc_step]
  refine r_lsr32 hrun (f_1032 hP) (h := fun x36 h36 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h36
  -- 1036
  rw [pc_step]
  refine r_ldp32L hrun (f_1036 hP) hs (i := off + 80) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun K0 K1 hK0 hK1 => ?_)
  rw [show off + 80 + 4 = off + 84 from by omega] at hK1
  -- 1040
  rw [pc_step]
  refine r_orr32lsl hrun (f_1040 hP) (h := fun x37 h37 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h37
  -- 1044
  rw [pc_step]
  refine r_lsr32 hrun (f_1044 hP) (h := fun x38 h38 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h38
  -- 1048
  rw [pc_step]
  refine r_and32 hrun (f_1048 hP) (h := fun x39 h39 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h39
  -- 1052
  rw [pc_step]
  refine r_ldp32L hrun (f_1052 hP) hs (i := off + 88) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by omega) (h := fun K2 K3 hK2 hK3 => ?_)
  rw [show off + 88 + 4 = off + 92 from by omega] at hK3
  -- 1056
  rw [pc_step]
  refine r_orr32lsl hrun (f_1056 hP) (h := fun x40 h40 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h40
  -- 1060
  rw [pc_step]
  refine r_orr32lsl hrun (f_1060 hP) (h := fun x41 h41 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h41
  -- 1064
  rw [pc_step]
  refine r_orr32lsl hrun (f_1064 hP) (h := fun x42 h42 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h42
  -- 1068
  rw [pc_step]
  refine r_stp32L hrun (f_1068 hP) hs (i := off + 36) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by rw [hL]; omega) (h := fun m1 hs1' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs1'
  obtain ⟨L1, eL1, hs1⟩ := sat_name hs1'
  clear hs1'
  have lL1 : L1.length = 512 := by rw [eL1]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, hL]; omega
  -- 1072
  rw [pc_step]
  refine r_and32m26 hrun (f_1072 hP) (h := fun x43 h43 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h43
  -- 1076
  rw [pc_step]
  refine r_adds32 hrun (f_1076 hP) (h := fun x44 q h44 hC => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h44
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hC
  -- 1080
  rw [pc_step]
  refine r_add64n hrun (f_1080 hP) (h := fun x45 h45 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h45
  -- 1084
  rw [pc_step]
  refine r_lsr32 hrun (f_1084 hP) (h := fun x46 h46 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h46
  -- 1088
  rw [pc_step]
  refine r_adc64 hrun (f_1088 hP) (h := fun x47 h47 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h47
  -- 1092
  rw [pc_step]
  refine r_stp32L hrun (f_1092 hP) hs1 (i := off + 44) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by rw [lL1]; omega) (h := fun m2 hs2' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs2'
  obtain ⟨L2, eL2, hs2⟩ := sat_name hs2'
  clear hs2'
  have lL2 : L2.length = 512 := by rw [eL2]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, lL1]; omega
  -- 1096
  rw [pc_step]
  refine r_orr32lsl hrun (f_1096 hP) (h := fun x48 h48 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h48
  -- 1100
  rw [pc_step]
  refine r_add64lsr hrun (f_1100 hP) (h := fun x49 h49 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h49
  -- 1104
  rw [pc_step]
  refine r_str32L hrun (f_1104 hP) hs2 (i := off + 52) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; exact addr_add _ _ _) (by rw [lL2]; omega) (h := fun m3 hs3' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs3'
  obtain ⟨L3, eL3, hs3⟩ := sat_name hs3'
  clear hs3'
  have lL3 : L3.length = 512 := by rw [eL3]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, lL2]; omega
  -- 1108
  rw [pc_step]
  refine r_orr32lsl hrun (f_1108 hP) (h := fun x50 h50 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h50
  -- 1112
  rw [pc_step]
  refine r_stp32L hrun (f_1112 hP) (rot12 hs3) (i := 0) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]; try rfl) (by omega) (h := fun m4 hs4' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs4'
  obtain ⟨M1, eM1, hs4''⟩ := sat_name hs4'
  have hs4 := rot12 hs4''
  clear hs4' hs4''
  have lM1 : M1.length = 16 := by rw [eM1]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, hmac]; try omega
  -- 1116
  rw [pc_step]
  refine r_lsr64 hrun (f_1116 hP) (h := fun x51 h51 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h51
  -- 1120
  rw [pc_step]
  refine r_add32lsl hrun (f_1120 hP) (h := fun x52 h52 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h52
  -- 1124
  rw [pc_step]
  refine r_add32lsl hrun (f_1124 hP) (h := fun x53 h53 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h53
  -- 1128
  rw [pc_step]
  refine r_stp32L hrun (f_1128 hP) (rot12 hs4) (i := 8) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]; try rfl) (by omega) (h := fun m5 hs5' => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs5'
  obtain ⟨M2, eM2, hs5''⟩ := sat_name hs5'
  have hs5 := rot12 hs5''
  clear hs5' hs5''
  have lM2 : M2.length = 16 := by rw [eM2]; simp only [List.length_append, List.length_take, List.length_drop, unpack32_length, lM1]; try omega
  -- 1132: ldp x20, x19, [sp, #16]
  rw [pc_step]
  refine r_ldp64sp hrun (f_1132 hP) hal (rot13 hs5) (i := 32) (by bv_omega) (by omega) hT20 hT19 (h := ?_)
  -- 1136: ldp x29, x30, [sp], #32
  rw [pc_step]
  refine r_ldp64spPost hrun (f_1136 hP) hal (rot13 hs5) (i := 16) (by bv_omega) (by omega) hT29 hT30 (h := ?_)
  -- 1140: ret
  rw [pc_step]
  refine r_ret hrun (f_1140 hP) (h := ?_)
  apply Run.done
  have esp : sp0 - 32#64 + 0x20#64 = sp0 := by bv_omega
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, esp]
  have hfin := fin_math H0.toNat H1.toNat H2.toNat H3.toNat H4.toNat K0.toNat K1.toNat K2.toNat K3.toNat
    x1.toNat x2.toNat x3.toNat x4.toNat x5.toNat x6.toNat x7.toNat x8.toNat x9.toNat x10.toNat x11.toNat x12.toNat x13.toNat x14.toNat x15.toNat x16.toNat x17.toNat x18.toNat x19.toNat x20.toNat x21.toNat x22.toNat x23.toNat x24.toNat x25.toNat x26.toNat x27.toNat x28.toNat x29.toNat x30.toNat x31.toNat x32.toNat x33.toNat x34.toNat x35.toNat x36.toNat x37.toNat x38.toNat x39.toNat x40.toNat x41.toNat x42.toNat x43.toNat x44.toNat x45.toNat x46.toNat x47.toNat x48.toNat x49.toNat x50.toNat x51.toNat x52.toNat x53.toNat q.c
    (by rw [hH0]; exact hb0) (by rw [hH1]; exact hb1) (by rw [hH2]; exact hb2) (by rw [hH3]; exact hb3)
    (by rw [hH4]; exact hb4) (by rw [hK0]; exact u32At_lt _ _) (by rw [hK1]; exact u32At_lt _ _) (by rw [hK2]; exact u32At_lt _ _) (by rw [hK3]; exact u32At_lt _ _)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 (by rw [h15]; rfl) h16 h17 h18 h19v h20v h21 (by rw [h22]; rfl) h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 hC h45 h46 h47 h48 h49 h50 h51 h52 h53
  obtain ⟨f0, f1, f2, f3⟩ := hfin
  have hN := tail_value L off hL hoff
  rw [← hH0, ← hH1, ← hH2, ← hH3, ← hH4, ← hK0, ← hK1, ← hK2, ← hK3] at hN
  have hM2 : M2 = numTo16LeBytes (limbVal (hLimb (L.drop off)) % p1305 +
      leBytesToNum (((L.drop off).drop 80).take 16)) := by
    rw [eM2, eM1, mac_splice mac hmac, hN]
    apply words_to_bytes <;> simp only [BitVec.toNat_setWidth]
    · exact f0
    · exact f1
    · exact f2
    · exact f3
  rw [hM2] at hs5
  refine hQ m5 _ q L3 lL3 hs5 ?_ ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  · intro k hk1 hk2
    repeat rw [upd_out _ _ _ hk1 hk2 (by decide)]

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305Boringssl

theorem block_ok {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl) :
    subroutine_ok (prog pl) (pl.base + BitVec.ofNat 64 364) Poly1305BoringsslV2.blocksSpecRw :=
  Poly1305BoringsslV2.internalOk_poly1305_update_rw.2 pl hP

set_option maxHeartbeats 4000000 in
/-- From offset 868 (`buf_used ≠ 0`): `add x1, x20, #0x38; mov x0, x20; bl poly1305_update`, the
call taken through `blocksSpecRw` on the 56 struct bytes `B` and the `j` buffered bytes `C`. -/
theorem fin_call {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {R : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {sp0 a o : BitVec 64} {off j : Nat} {A B C D mac T0 W : List (BitVec 8)} {F : SepProp}
    {Q : State → Prop}
    (hrun : s0.status = .Running) (hal : (sp0 - 32#64) &&& 0b1111#64 = 0#64)
    (hR20 : R 20#5 = a + BitVec.ofNat 64 off) (hx2 : (R 2#5).toNat = j)
    (hA : A.length = off) (hB : B.length = 56) (hC : C.length = j) (hT0 : T0.length = 16)
    (hok : StateOk B)
    (hs : m ⊨ (a ↦ₛ (A ++ B ++ (C ++ D))) ∗ (o ↦ₛ mac) ∗ ((sp0 - 48#64) ↦ₛ (T0 ++ W)) ∗ F)
    (hK : ∀ (sf : State) (T0' B' : List (BitVec 8)), sf.status = .Running →
      calleeSavedVRegs sf = VRegFile.calleeSaved ⟨v⟩ → KeptRegs sf R → T0'.length = 16 →
      B'.length = 56 → StateOk B' →
      limbVal (hLimb B') % p1305 =
        accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) C % p1305 →
      (sf.mem ⊨ (a ↦ₛ (A ++ B' ++ (C ++ D))) ∗ (o ↦ₛ mac) ∗ ((sp0 - 48#64) ↦ₛ (T0' ++ W)) ∗ F) →
      Run pl (mkS sf (pl.base + BitVec.ofNat 64 880) sf.regs.regs (sp0 - 32#64) sf.pstate sf.mem
        sf.vregs.regs) Q) :
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 868) R (sp0 - 32#64) ps m v) Q := by
  -- 868: add x1, x20, #0x38
  refine r_addImm64 hrun (f_868 hP) (h := ?_)
  rw [pc_step]
  -- 872: mov x0, x20
  refine r_mov64 hrun (f_872 hP) (h := ?_)
  rw [pc_step]
  -- 876: bl
  set R2 := upd (upd R 1#5 (R 20#5 + BitVec.ofNat 64 (0x038#12 : BitVec 12).toNat)) 0#5
    (upd R 1#5 (R 20#5 + BitVec.ofNat 64 (0x038#12 : BitVec 12).toNat) 20#5) with hR2
  -- the heap, split for the callee
  have hsplit : (a ↦ₛ (A ++ B ++ (C ++ D))) = (a ↦ₛ A) ∗ ((a + BitVec.ofNat 64 off) ↦ₛ B) ∗
      ((a + BitVec.ofNat 64 (off + 56)) ↦ₛ C) ∗ ((a + BitVec.ofNat 64 (off + 56 + j)) ↦ₛ D) := by
    rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
    simp only [List.length_append, hA, hB, hC, addr_add, sepConj_assoc]
  have hTs : ((sp0 - 48#64) ↦ₛ (T0 ++ W)) =
      ((sp0 - 48#64) ↦ₛ T0) ∗ ((sp0 - 48#64 + BitVec.ofNat 64 16) ↦ₛ W) := by
    rw [pointsToBytes_append, hT0]
  rw [hsplit, hTs] at hs
  set Fc := (a ↦ₛ A) ∗ ((a + BitVec.ofNat 64 (off + 56 + j)) ↦ₛ D) ∗ (o ↦ₛ mac) ∗
    ((sp0 - 48#64 + BitVec.ofNat 64 16) ↦ₛ W) ∗ F with hFc
  have h1 : m ⊨ ((sp0 - 48#64) ↦ₛ T0) ∗ ((a + BitVec.ofNat 64 off) ↦ₛ B) ∗
      ((a + BitVec.ofNat 64 (off + 56)) ↦ₛ C) ∗ Fc := by
    rw [hFc]; exact Satisfies.of_eq hs
  have h2 := sat_sep_mono h1 (bytes_entails_memRegion _ _)
  rw [hT0] at h2
  set S1 := mkS s0 (pl.base + BitVec.ofNat 64 364) (upd R2 30#5 (pl.base + BitVec.ofNat 64 876 + 4#64))
    (sp0 - 32#64) ps m v with hS1
  have e0 : S1.readReg64 Reg.x0 = a + BitVec.ofNat 64 off := by
    simp [hS1, hR2, Reg.x0, upd_apply, hR20]
  have e1 : S1.readReg64 Reg.x1 = a + BitVec.ofNat 64 (off + 56) := by
    simp only [hS1, hR2, Reg.x1, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, hR20]
    rw [← addr_add]; rfl
  have e2 : (S1.readReg64 Reg.x2).toNat = C.length := by
    simp only [hS1, hR2, Reg.x2, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, hx2, hC]
  have esf : stackFrame S1 16 = memRegion (sp0 - 48#64) 16 := by
    show memRegion (sp0 - 32#64 - BitVec.ofNat 64 16) 16 = _
    rw [show sp0 - 32#64 - BitVec.ofNat 64 16 = sp0 - 48#64 by bv_omega]
  refine Run.call Poly1305BoringsslV2.blocksSpecRw (block_ok hP) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (B, C) Fc hrun (f_876 hP) hal ?_ ?_
  · show m ⊨ (⌜StateOk B ∧ (S1.readReg64 Reg.x2).toNat = C.length⌝ ∗
      (S1.readReg64 Reg.x0 ↦ₛ B) ∗ (S1.readReg64 Reg.x1 ↦ₛ C) ∗ stackFrame S1 16) ∗ Fc
    rw [e0, e1, esf, sepConj_assoc, sat_pure_sep]
    exact ⟨⟨hok, e2⟩, Satisfies.of_eq h2⟩
  · intro sf hrunf hpcf hspf hkept hvf hpost
    change sf.mem ⊨ ((∃∗ st' : List (BitVec 8), (S1.readReg64 Reg.x0 ↦ₛ st') ∗
          ⌜StateOk st' ∧ st'.take 36 = B.take 36 ∧
            limbVal (hLimb st') % p1305 =
              accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) C % p1305⌝) ∗
        (S1.readReg64 Reg.x1 ↦ₛ C) ∗ stackFrame sf 16) ∗ Fc at hpost
    rw [e0, e1, sepConj_assoc, sepExists_sepConj, sat_sepExists] at hpost
    obtain ⟨B', hpost⟩ := hpost
    have hp1 := Satisfies.of_eq hpost (Q := ⌜StateOk B' ∧ B'.take 36 = B.take 36 ∧
            limbVal (hLimb B') % p1305 =
              accumulate (limbVal (rLimb B)) (limbVal (hLimb B)) C % p1305⌝ ∗
      (stackFrame sf 16 ∗ ((a + BitVec.ofNat 64 off) ↦ₛ B') ∗
        ((a + BitVec.ofNat 64 (off + 56)) ↦ₛ C) ∗ Fc))
    rw [sat_pure_sep] at hp1
    obtain ⟨⟨hok', -, hacc'⟩, hp2⟩ := hp1
    have esf' : stackFrame sf 16 = memRegion (sp0 - 48#64) 16 := by
      show memRegion (sf.sp - BitVec.ofNat 64 16) 16 = _
      rw [hspf, show sp0 - 32#64 - BitVec.ofNat 64 16 = sp0 - 48#64 by bv_omega]
    rw [esf'] at hp2
    have hp3 := sat_sep_mono hp2 (memRegion_entails_bytes _ 16 (by norm_num))
    rw [sepExists_sepConj, sat_sepExists] at hp3
    obtain ⟨T0', hp3⟩ := hp3
    rw [sepConj_assoc, sat_pure_sep] at hp3
    obtain ⟨hT0', hp3⟩ := hp3
    have hB' : B'.length = 56 := hok'.1
    have hrb : mkS sf (pl.base + BitVec.ofNat 64 880) sf.regs.regs (sp0 - 32#64) sf.pstate sf.mem
        sf.vregs.regs = sf := by
      rw [show pl.base + BitVec.ofNat 64 880 = sf.pc by rw [hpcf, pc_add], ← hspf]; rfl
    refine Run.congr hrb (hK sf T0' B' hrunf hvf ?_ hT0' hB' hok' hacc' ?_)
    · intro k hk1 hk2
      rw [hkept k hk1 hk2, hR2, upd_ne, upd_ne]
      · intro e; subst e; simp at hk1
      · intro e; subst e; simp at hk1
    · have hsplit' : (a ↦ₛ (A ++ B' ++ (C ++ D))) = (a ↦ₛ A) ∗ ((a + BitVec.ofNat 64 off) ↦ₛ B') ∗
          ((a + BitVec.ofNat 64 (off + 56)) ↦ₛ C) ∗ ((a + BitVec.ofNat 64 (off + 56 + j)) ↦ₛ D) := by
        rw [pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
        simp only [List.length_append, hA, hB', hC, addr_add, sepConj_assoc]
      have hTs' : ((sp0 - 48#64) ↦ₛ (T0' ++ W)) =
          ((sp0 - 48#64) ↦ₛ T0') ∗ ((sp0 - 48#64 + BitVec.ofNat 64 16) ↦ₛ W) := by
        rw [pointsToBytes_append, hT0']
      rw [hsplit', hTs']
      rw [hFc] at hp3
      exact Satisfies.of_eq hp3

end Poly1305BoringsslV2.GoalFin
end

section
set_option autoImplicit false

namespace Poly1305BoringsslV2.GoalFin

open Arm64 Arm64.Obj Poly1305BoringsslV2.GoalCall Poly1305Boringssl

set_option maxHeartbeats 8000000 in
/-- `CRYPTO_poly1305_finish` from its entry (text offset 832) to `ret`, on the abstract state. -/
theorem fin_run {pl : Placement} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {sp0 a o : BitVec 64} {st key msg mac T : List (BitVec 8)} {F : SepProp} {Q : State → Prop}
    (hrun : s0.status = .Running) (hal : sp0 &&& 0b1111#64 = 0#64)
    (hr0 : r 0#5 = a) (hr1 : r 1#5 = o)
    (hst : st.length = 512) (hkey : key.length = 32) (hmac : mac.length = 16) (hT : T.length = 48)
    (hrep : Poly1305BoringsslV2.Rep a st key msg)
    (hs : m ⊨ (a ↦ₛ st) ∗ (o ↦ₛ mac) ∗ ((sp0 - 48#64) ↦ₛ T) ∗ F)
    (hQ : ∀ (s1 : State) (v' : BitVec 5 → BitVec 128) (m' : Memory) (r' : BitVec 5 → BitVec 64)
      (ps' : PState) (L' T' : List (BitVec 8)), s1.status = .Running →
      VRegFile.calleeSaved ⟨v'⟩ = VRegFile.calleeSaved ⟨v⟩ → L'.length = 512 → T'.length = 48 →
      (m' ⊨ (a ↦ₛ L') ∗ (o ↦ₛ poly1305Mac msg key) ∗ ((sp0 - 48#64) ↦ₛ T') ∗ F) →
      r' 19#5 = r 19#5 → r' 20#5 = r 20#5 → r' 29#5 = r 29#5 →
      (∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r' k = r k) →
      Q (mkS s1 (r 30#5) r' sp0 ps' m' v')) :
    Run pl (mkS s0 (pl.base + BitVec.ofNat 64 832) r sp0 ps m v) Q := by
  obtain ⟨-, -, hok, hrv, hbu, hbuf, hkf, hacc⟩ := hrep
  generalize hoffdef : (64 - a.toNat % 64) % 64 = off at hok hrv hbu hbuf hkf hacc
  have hoff : off < 64 := by omega
  generalize hSdef : st.drop off = S at hok hrv hbu hbuf hkf hacc
  have hSl : S.length = 512 - off := by rw [← hSdef]; simp [hst]
  have hal32 : (sp0 - 32#64) &&& 0b1111#64 = 0#64 := by
    have e : ∀ y : BitVec 64, (y &&& 0b1111#64).toNat = y.toNat % 16 := by
      intro y
      rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat hal
    rw [e] at this ⊢
    simp [BitVec.toNat_sub] at this ⊢
    omega
  -- 832: stp x29, x30, [sp, #-32]!
  refine r_stp64spPre hrun (f_832 hP) hal (rot13 hs) (i := 16) (by bv_omega) (by omega)
    (h := fun m1 hs1 => ?_)
  rw [show sp0 + 0xffffffffffffffe0#64 = sp0 - 32#64 by bv_omega, pc_step]
  -- 836: neg w8, w0
  refine r_neg32 hrun (f_836 hP) (h := fun x8 h8 => ?_)
  rw [hr0] at h8
  rw [pc_step]
  -- 840: stp x20, x19, [sp, #16]
  refine r_stp64sp hrun (f_840 hP) hal32 hs1 (i := 32) (by bv_omega) (by simp [hT])
    (h := fun m2 hs2 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs2
  rw [frame_eq T hT] at hs2
  rw [pc_step]
  -- 844: mov x19, x1
  refine r_mov64 hrun (f_844 hP) (h := ?_)
  rw [pc_step]
  -- 848: and x8, x8, #0x3f
  refine r_and64_3f hrun (f_848 hP) (h := fun x8' h8' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at h8'
  have hx8 : x8' = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [h8', h8, BitVec.toNat_ofNat]
    omega
  rw [pc_step]
  -- 852: mov x29, sp
  refine r_movSp hrun (f_852 hP) (h := ?_)
  rw [pc_step]
  -- 856: add x20, x0, x8
  refine r_add64 hrun (f_856 hP) (h := ?_)
  rw [pc_step]
  -- 860: ldr x2, [x20, #0x48]
  refine r_ldr64L hrun (f_860 hP) (rot12 hs2) (A := a) (L := st) (i := off + 72)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8]; exact addr_add _ _ _)
    (by omega) (h := fun x2 h2 => ?_)
  have hdd : (st.drop off).drop 72 = st.drop (off + 72) := by
    rw [List.drop_drop]; try (congr 1; omega)
  rw [← hdd, hSdef, hbu] at h2
  rw [pc_step]
  -- the facts `fin_tail` and `fin_call` need about the registers
  have hT2 := slots (T.take 16) (by simp [hT]) (r 29#5) (r 30#5) (r 20#5) (r 19#5)
  obtain ⟨hT2l, hT29, hT30, hT20, hT19⟩ := hT2
  have hA : (st.take off).length = off := by simp [hst]; omega
  have hB : (S.take 56).length = 56 := by simp [hSl]; omega
  have hsplit : st = st.take off ++ S.take 56 ++ S.drop 56 := by
    rw [List.append_assoc, List.take_append_drop, ← hSdef, List.take_append_drop]
  have hkey' : ((S.drop 56).drop 24).take 16 = key.drop 16 := by
    rw [List.drop_drop]; exact hkf
  have hRv : limbVal (rLimb (S.take 56)) = clamp (leBytesToNum (key.take 16)) := by
    rw [limbVal_rLimb_take]; exact hrv
  -- 864: cbz x2, 880
  by_cases hz : msg.length % 16 = 0
  · refine r_cbz_t hrun (f_864 hP) (hz := ?_) (h := ?_)
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      rw [h2, hz]; rfl
    rw [pc_add]
    have hk : msg.length / 16 * 16 = msg.length := by omega
    rw [hk, List.take_of_length_le (le_refl _)] at hacc
    have hacc' : limbVal (hLimb (S.take 56)) % p1305 =
        accumulate (clamp (leBytesToNum (key.take 16))) 0 msg % p1305 := by
      rw [limbVal_hLimb_take]; exact hacc
    have hb := tail_bounds (st.take off) (S.take 56) (S.drop 56) off hA hok
    rw [← hsplit] at hb
    obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
    refine fin_tail hP hrun hst hoff hmac hT2l
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr1]) hal32 (rot13' hs2)
      hT29 hT30 hT20 hT19 hb0 hb1 hb2 hb3 hb4 ?_
    intro m' r' ps' L' hL' hm' h19 h20 h29 h30 hk'
    rw [hsplit, mac_eq hA hB hacc' hkey' hkey] at hm'
    refine hQ s0 v m' r' ps' L' _ hrun rfl hL' hT2l hm' h19 h20 h29 ?_
    intro k hk1 hk2
    rw [hk' k hk1 hk2]
    repeat rw [upd_out _ _ _ hk1 hk2 (by decide)]
  · refine r_cbz_f hrun (f_864 hP) (hz := ?_) (h := ?_)
    · intro e
      have := congrArg BitVec.toNat e
      simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h2] at this
      exact hz this
    rw [pc_step]
    set j := msg.length % 16 with hj
    have hC : ((S.drop 56).take j).length = j := by simp [hSl]; omega
    have hst' : st = st.take off ++ S.take 56 ++ ((S.drop 56).take j ++ (S.drop 56).drop j) := by
      rw [List.take_append_drop]; exact hsplit
    rw [hst'] at hs2
    refine fin_call hP (A := st.take off) (B := S.take 56) (C := (S.drop 56).take j)
      (D := (S.drop 56).drop j) (T0 := T.take 16) hrun hal32
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h2])
      hA hB hC (by simp [hT]) hok (rot13' hs2) ?_
    intro sf T0' B' hrunf hvf hkept hT0' hB' hok' hacc' hm
    have hT3 := slots T0' hT0' (r 29#5) (r 30#5) (r 20#5) (r 19#5)
    obtain ⟨hT3l, hT29', hT30', hT20', hT19'⟩ := hT3
    have hL3 : (st.take off ++ B' ++ ((S.drop 56).take j ++ (S.drop 56).drop j)).length = 512 := by
      simp only [List.length_append, hA, hB', List.take_append_drop]; simp [hSl]; omega
    have hb := tail_bounds (st.take off) B' ((S.drop 56).take j ++ (S.drop 56).drop j) off hA hok'
    obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
    -- the accumulator after the call
    have hacc2 : limbVal (hLimb B') % p1305 =
        accumulate (clamp (leBytesToNum (key.take 16))) 0 msg % p1305 := by
      rw [hacc', hRv, limbVal_hLimb_take,
        Poly1305Boringssl.ProofV2.accumulate_mod _ _ _ _ hacc, hbuf,
        ← accumulate_append _ (msg.length / 16) 0 _ _ (by simp; omega), List.take_append_drop]
    refine fin_tail hP (s1 := sf) (r := sf.regs.regs) hrunf hL3 hoff hmac hT3l
      (by rw [hkept 20#5 (by decide) (by decide)]
          simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr0, hx8])
      (by rw [hkept 19#5 (by decide) (by decide)]
          simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, hr1])
      hal32 hm hT29' hT30' hT20' hT19' hb0 hb1 hb2 hb3 hb4 ?_
    intro m' r' ps' L' hL' hm' h19 h20 h29 h30 hk'
    rw [List.take_append_drop, mac_eq hA hB' hacc2 hkey' hkey] at hm'
    refine hQ sf sf.vregs.regs m' r' ps' L' _ hrunf hvf hL' hT3l hm' h19 h20 h29 ?_
    intro k hk1 hk2
    rw [hk' k hk1 hk2, hkept k (by omega) (by omega)]
    repeat rw [upd_out _ _ _ hk1 hk2 (by decide)]

/-- The returned state meets `finishSpec Rep`'s normal outcome. -/
theorem fin_outcome {s0 s1 : State} {st key msg mac : List (BitVec 8)} {R : SepProp}
    {v' : BitVec 5 → BitVec 128} {m' : Memory} {r' : BitVec 5 → BitVec 64} {ps' : PState}
    {L' T' : List (BitVec 8)} (hrun1 : s1.status = .Running)
    (hv : VRegFile.calleeSaved ⟨v'⟩ = VRegFile.calleeSaved ⟨s0.vregs.regs⟩)
    (hL' : L'.length = 512) (hT' : T'.length = 48)
    (hm : m' ⊨ (s0.readReg64 Reg.x0 ↦ₛ L') ∗ (s0.readReg64 Reg.x1 ↦ₛ poly1305Mac msg key) ∗
      ((s0.sp - 48#64) ↦ₛ T') ∗ R)
    (h19 : r' 19#5 = s0.regs.regs 19#5) (h20 : r' 20#5 = s0.regs.regs 20#5)
    (h29 : r' 29#5 = s0.regs.regs 29#5)
    (hk : ∀ k : BitVec 5, 21 ≤ k.toNat → k.toNat < 29 → r' k = s0.regs.regs k) :
    SubroutineOutcome (finishSpec Poly1305BoringsslV2.Rep) (st, key, msg, mac) R s0
      (mkS s1 (s0.regs.regs 30#5) r' s0.sp ps' m' v') := by
  left
  refine ⟨⟨?_, rfl, hrun1⟩, ⟨rfl, ?_⟩, ?_⟩
  · simp [readGpr_unfold, Reg.lr]
  · simp only [CalleeSavedPreserved, readGpr_unfold, mkS_regs, Reg.fp, BitVec.reduceEq, ↓reduceIte]
    refine ⟨h19, h20, hk _ (by decide) (by decide), hk _ (by decide) (by decide),
      hk _ (by decide) (by decide), hk _ (by decide) (by decide), hk _ (by decide) (by decide),
      hk _ (by decide) (by decide), hk _ (by decide) (by decide), hk _ (by decide) (by decide),
      h29, hv⟩
  · show m' ⊨ ((∃∗ st' : List (BitVec 8), ⌜st'.length = 512⌝ ∗ (s0.readReg64 Reg.x0 ↦ₛ st')) ∗
        (s0.readReg64 Reg.x1 ↦ₛ poly1305Mac msg key) ∗ memRegion (s0.sp - BitVec.ofNat 64 48) 48) ∗ R
    rw [sepConj_assoc, sepExists_sepConj, sat_sepExists]
    refine ⟨L', ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨hL', ?_⟩
    have h1 := Satisfies.of_eq hm (Q := ((s0.sp - 48#64) ↦ₛ T') ∗ (s0.readReg64 Reg.x0 ↦ₛ L') ∗
      (s0.readReg64 Reg.x1 ↦ₛ poly1305Mac msg key) ∗ R)
    have h2 := sat_sep_mono h1 (bytes_entails_memRegion _ _)
    rw [hT'] at h2
    exact Satisfies.of_eq h2

set_option maxHeartbeats 4000000 in
/-- **`CRYPTO_poly1305_finish` meets `finishSpec Rep`** (a reduction to the published contract
`Poly1305BoringsslV2.internalOk_poly1305_update_rw` of the block routine). -/
theorem finishOk_rep : Poly1305BoringsslV2.finishOk Poly1305BoringsslV2.Rep := by
  refine ⟨by decide, fun pl hP => ?_⟩
  intro x R s0 hpc hrun hpre hal
  obtain ⟨st, key, msg, mac⟩ := x
  have hfa : Poly1305BoringsslV2.boringsslPoly1305Lib.fnAddr pl "CRYPTO_poly1305_finish" =
      pl.base + BitVec.ofNat 64 832 := rfl
  rw [hfa] at hpc
  simp only [ToBaseSpec.toSpec, finishSpec] at hpre ⊢
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hlen, hrep, hmac⟩, hpre⟩ := hpre
  have hkey : key.length = 32 := hrep.2.1
  have hal0 : s0.sp &&& 0b1111#64 = 0#64 := by simpa [State.spAligned] using hal
  have h1 := Satisfies.of_eq hpre (Q := stackFrame s0 48 ∗
    (s0.readReg64 Reg.x0 ↦ₛ st) ∗ (s0.readReg64 Reg.x1 ↦ₛ mac) ∗ R)
  have h2 := sat_sep_mono h1 (memRegion_entails_bytes _ 48 (by norm_num))
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨T, h2⟩ := h2
  rw [sepConj_assoc, sat_pure_sep] at h2
  obtain ⟨hT, h2⟩ := h2
  change Run pl s0 (SubroutineOutcome (finishSpec Poly1305BoringsslV2.Rep) (st, key, msg, mac) R s0)
  refine Run.congr (s' := mkS s0 (pl.base + BitVec.ofNat 64 832) s0.regs.regs s0.sp s0.pstate
    s0.mem s0.vregs.regs) (by rw [← hpc]; rfl) ?_
  refine fin_run hP (a := s0.readReg64 Reg.x0) (o := s0.readReg64 Reg.x1) hrun hal0
    (by simp [readGpr_unfold, Reg.x0]) (by simp [readGpr_unfold, Reg.x1]) hlen hkey hmac hT hrep
    (Satisfies.of_eq h2) ?_
  intro s1 v' m' r' ps' L' T' hrun1 hv hL' hT' hm h19 h20 h29 hk
  exact fin_outcome hrun1 hv hL' hT' hm h19 h20 h29 hk

end Poly1305BoringsslV2.GoalFin

/-- The target statement. -/
theorem Poly1305BoringsslV2.chk_finishOk_rep : Poly1305BoringsslV2.finishOk Poly1305BoringsslV2.Rep :=
  Poly1305BoringsslV2.GoalFin.finishOk_rep
end

theorem solution : Poly1305BoringsslV2.finishOk Poly1305BoringsslV2.Rep := Poly1305BoringsslV2.chk_finishOk_rep
