-- Prove2me | solution 1 for DynApproxIdx.Main.balanced_bucket_report
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:04:56.668227+00:00
-- url     : https://prove2.me/submissions/6edf26f8-545f-4429-9609-24db5cf2f187

import Definitions.hex_3e.hex_63.Def_DynApproxIdx_Main_BalancedOracleProgram

namespace DynApproxIdx.Main.OracleBlocks

open DynBrooks

/-- Natural-number view of an oracle-machine state at a block boundary. -/
structure NState where
  pc : ℕ
  mem : ℕ → ℕ
  input : List ℕ
  output : List ℕ
  calls : ℕ

inductive Op where
  | one (i : ℕ)
  | add (i j k : ℕ)
  | sub (i j k : ℕ)
  | load (i j : ℕ)
  | store (i j : ℕ)
  | write (i : ℕ)
  | read (i : ℕ)
  | jump (target : ℕ)
  | ltJump (i j target : ℕ)
  deriving DecidableEq

def Op.code : Op → Program
  | .one i => [.one i]
  | .add i j k => [.add i j k]
  | .sub i j k => [.sub i j k]
  | .load i j => [.load i j]
  | .store i j => [.store i j]
  | .write i => [.write i]
  | .read i => [.read i]
  | .jump t => [.jmp t]
  | .ltJump i j t => [.sub 29 i j, .bltz 29 t]

def NState.put (s : NState) (i x : ℕ) : NState :=
  {s with pc := s.pc+1, mem := Function.update s.mem i x}

def Op.eval (m : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) : Op → NState
  | .one i => s.put i 1
  | .add i j k => s.put i (s.mem j+s.mem k)
  | .sub i j k => s.put i (s.mem j-s.mem k)
  | .load i j => s.put i (s.mem (s.mem j))
  | .store i j => s.put (s.mem i) (s.mem j)
  | .write i => {s with pc:=s.pc+1,output:=s.output++[s.mem i]}
  | .read i =>
    match s.input with
    | [] => {(s.put i (oracleReply m f s.output)) with calls:=s.calls+1}
    | x::xs => {(s.put i x) with input:=xs}
  | .jump t => {s with pc:=t}
  | .ltJump i j t => {s with pc:=if s.mem i < s.mem j then t else s.pc+2}

/-- Those registers clobbered by the pivot or the two-instruction comparison. -/
def Visible (r : ℕ) : Prop := r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 8 ∧ r ≠ 29

def Encodes {w : ℕ} (a : Config w × ℕ) (s : NState) : Prop :=
  a.1.pc=s.pc ∧ a.1.input=s.input ∧ a.1.output=s.output ∧ a.2=s.calls ∧
    ∀ r, Visible r → a.1.mem r = BitVec.ofNat w (s.mem r)

/-- Sufficient local conditions for natural arithmetic and addressing to agree with execution
at the chosen width. Temporary comparison results may wrap. -/
def Op.Valid (w : ℕ) (s : NState) : Op → Prop
  | .one _ | .read _ | .jump _ => True
  | .add _ j k => Visible j ∧ Visible k
  | .sub _ j k => Visible j ∧ Visible k ∧ s.mem k ≤ s.mem j
  | .load _ j => Visible j ∧ Visible (s.mem j) ∧ s.mem j < 2^w
  | .store i j => Visible i ∧ Visible j ∧ s.mem i < 2^w
  | .write i => Visible i ∧ s.mem i < 2^w
  | .ltJump i j _ => Visible i ∧ Visible j ∧ s.mem i < 2^(w-1) ∧ s.mem j < 2^(w-1)

end DynApproxIdx.Main.OracleBlocks
open DynApproxIdx.Main DynBrooks DynApproxIdx.Main.OracleBlocks
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
private theorem difference_sign {w : ℕ} (a b : BitVec w) (h : a.msb = b.msb) :
    (a-b).msb = decide (a.toNat < b.toNat) := by
  cases w with
  | zero =>
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    simp [ha,hb]
  | succ n =>
    have ha := a.toNat_lt_twoPow_of_le (Nat.le_refl _)
    have hb := b.toNat_lt_twoPow_of_le (Nat.le_refl _)
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, decide_eq_decide] at h
    rw [BitVec.msb_eq_decide, decide_eq_decide]
    by_cases hlt : a.toNat < b.toNat
    · have hlt' : a < b := hlt
      rw [BitVec.toNat_sub_of_lt hlt']
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega
    · have hge : b ≤ a := by change b.toNat ≤ a.toNat; omega
      rw [BitVec.toNat_sub_of_le hge]
      simp only [Nat.succ_sub_one, pow_succ] at *
      omega

private theorem natSign {w : ℕ} (a b : ℕ) (ha : a<2^(w-1)) (hb : b<2^(w-1)) :
    (BitVec.ofNat w a - BitVec.ofNat w b).msb = decide (a<b) := by
  have monot := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  have ha' := lt_of_lt_of_le ha monot
  have hb' := lt_of_lt_of_le hb monot
  have aw : (BitVec.ofNat w a).toNat = a := Nat.mod_eq_of_lt ha'
  have bw : (BitVec.ofNat w b).toNat = b := Nat.mod_eq_of_lt hb'
  rw [difference_sign,aw,bw]
  simp only [BitVec.msb_eq_decide,aw,bw,decide_eq_decide]
  omega


private theorem update_mem {w : ℕ} (a : ℕ → BitVec w) (s : ℕ → ℕ)
    (enc : ∀ r, Visible r → a r=BitVec.ofNat w (s r)) (i v : ℕ) :
    ∀ r, Visible r → Function.update a i (BitVec.ofNat w v) r =
      BitVec.ofNat w (Function.update s i v r) := by
  intro r hr
  by_cases eq : r=i
  · subst r; simp
  · simpa only [Function.update_of_ne eq] using enc r hr

private theorem update_one {w : ℕ} (a : ℕ → BitVec w) (s : ℕ → ℕ)
    (enc : ∀ r, Visible r → a r=BitVec.ofNat w (s r)) (i : ℕ) :
    ∀ r, Visible r → Function.update a i 1 r = BitVec.ofNat w (Function.update s i 1 r) :=
  update_mem a s enc i 1

private theorem ofNat_sub_valid {w a b : ℕ} (h : b ≤ a) :
    BitVec.ofNat w a - BitVec.ofNat w b = BitVec.ofNat w (a-b) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  simp [BitVec.ofNat_add]

private theorem block_step {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (m : ℕ) (f : ℕ → ℕ → ℕ)
    (s : NState) (a : Config w × ℕ) (op : OracleBlocks.Op)
    (block : ∀ i < op.code.length, P[s.pc+i]?=op.code[i]?)
    (enc : Encodes a s) (valid : op.Valid w s) :
    Encodes ((oStep P ω m f)^[op.code.length] a) (op.eval m f s) ∧
      ((oStep P ω m f)^[op.code.length] a).1.coinPos = a.1.coinPos := by
  obtain ⟨c,cnt⟩ := a
  obtain ⟨pc,inp,out,count,mem⟩ := enc
  change c.pc=s.pc at pc
  change c.input=s.input at inp
  change c.output=s.output at out
  change cnt=s.calls at count
  change ∀ r, Visible r → c.mem r=BitVec.ofNat w (s.mem r) at mem
  cases op with
  | one i =>
    have fetch : P[c.pc]?=some (.one i) := by rw [pc];exact block 0 (by simp [Op.code])
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    exact update_one c.mem s.mem mem i
  | add i j k =>
    have fetch : P[c.pc]?=some (.add i j k) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vj,vk⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    rw [mem j vj,mem k vk,←BitVec.ofNat_add]; exact update_mem _ _ mem _ _
  | sub i j k =>
    have fetch : P[c.pc]?=some (.sub i j k) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vj,vk,le⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    rw [mem j vj,mem k vk,ofNat_sub_valid le]; exact update_mem _ _ mem _ _
  | load i j =>
    have fetch : P[c.pc]?=some (.load i j) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vj,vp,cap⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    rw [mem j vj,show (BitVec.ofNat w (s.mem j)).toNat=s.mem j from Nat.mod_eq_of_lt cap,mem _ vp]; exact update_mem _ _ mem _ _
  | store i j =>
    have fetch : P[c.pc]?=some (.store i j) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vi,vj,cap⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    rw [mem i vi,show (BitVec.ofNat w (s.mem i)).toNat=s.mem i from Nat.mod_eq_of_lt cap,mem j vj]; exact update_mem _ _ mem _ _
  | write i =>
    have fetch : P[c.pc]?=some (.write i) := by rw [pc];exact block 0 (by simp [Op.code])
    obtain ⟨vi,cap⟩ := valid
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    exact ⟨by rw [mem i vi,show (BitVec.ofNat w (s.mem i)).toNat=s.mem i from Nat.mod_eq_of_lt cap],mem⟩
  | read i =>
    have fetch : P[c.pc]?=some (.read i) := by rw [pc];exact block 0 (by simp [Op.code])
    cases hi : s.input with
    | nil =>
      have ci : c.input=[] := inp.trans hi
      simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,ci,fetch,
        Option.some.injEq,Instr.read.injEq,exists_eq',and_self,if_true,step,feed,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put,hi]
      simp only [pc,inp,hi,out,count,eq_self,true_and,and_true]
      exact update_mem c.mem s.mem mem _ _
    | cons x xs =>
      have ci : c.input=x::xs := inp.trans hi
      simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,ci,fetch,
        Option.some.injEq,Instr.read.injEq,List.cons_ne_nil,and_false,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put,hi]
      simp only [pc,out,count,eq_self,true_and,and_true]
      exact update_mem c.mem s.mem mem _ _
  | jump t =>
    have fetch : P[c.pc]?=some (.jmp t) := by rw [pc];exact block 0 (by simp [Op.code])
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_one,oStep,IsCompleted,fetch,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,step,Config.assign,Encodes,OracleBlocks.Op.eval,NState.put]
    simp only [pc,inp,out,count,eq_self,true_and,and_true]
    exact mem
  | ltJump i j target =>
    obtain ⟨vi,vj,ci,cj⟩ := valid
    have fst : P[c.pc]?=some (.sub 29 i j) := by rw [pc];exact block 0 (by simp [Op.code])
    have snd : P[c.pc+1]?=some (.bltz 29 target) := by rw [pc];exact block 1 (by simp [Op.code])
    have sign : (c.mem i-c.mem j).msb=decide (s.mem i < s.mem j) := by rw [mem i vi,mem j vj];exact natSign _ _ ci cj
    have sf : ∀ r, Visible r → Function.update c.mem 29 (c.mem i-c.mem j) r=BitVec.ofNat w (s.mem r) :=
      fun r hr => (Function.update_of_ne hr.2.2.2 _ _).trans (mem r hr)
    simp only [OracleBlocks.Op.code,List.length_cons,List.length_nil,Nat.zero_add,Function.iterate_succ_apply,Function.iterate_zero,id_eq,oStep,IsCompleted,fst,snd,step,Config.assign,Option.some.injEq,reduceCtorEq,exists_const,false_and,if_false,Function.update_self,sign]
    split <;> rename_i h
    · have h' := of_decide_eq_true h
      simpa [Encodes,OracleBlocks.Op.eval,h',inp,out,count] using sf
    · have h' : ¬s.mem i < s.mem j := by simpa using h
      simpa [Encodes,OracleBlocks.Op.eval,h',pc,inp,out,count,Nat.add_assoc] using sf


private def MachinePath (w m : ℕ) (f : ℕ → ℕ → ℕ) (s t : NState) (ticks : ℕ) : Prop :=
  ∀ (ω : ℕ → BitVec w) (a : Config w × ℕ), Encodes a s →
    Encodes ((oStep balancedOracleProgram ω m f)^[ticks] a) t ∧
    ((oStep balancedOracleProgram ω m f)^[ticks] a).1.coinPos=a.1.coinPos

private theorem pathTrans {w m : ℕ} {f : ℕ → ℕ → ℕ} {s t u : NState} {x y : ℕ}
    (a : MachinePath w m f s t x) (b : MachinePath w m f t u y) : MachinePath w m f s u (x+y) := by
  intro ω z enc
  obtain ⟨mid,coin⟩ := a ω z enc
  obtain ⟨fin,coin'⟩ := b ω _ mid
  rw [Nat.add_comm,Function.iterate_add_apply]
  exact ⟨fin,coin'.trans coin⟩

private def BProc (m : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) (ops : List OracleBlocks.Op) : NState :=
  ops.foldl (fun st op => op.eval m f st) s

private def AllValid (w m : ℕ) (f : ℕ → ℕ → ℕ) (s : NState) : List OracleBlocks.Op → Prop
  | [] => True
  | op :: ops => op.Valid w s ∧ AllValid w m f (op.eval m f s) ops

private def Linked (pc : ℕ) : List OracleBlocks.Op → Prop
  | [] => True
  | op::ops => (∀ i : Fin op.code.length, balancedOracleProgram[pc+i.val]?=op.code[i.val]?) ∧ Linked (pc+op.code.length) ops

private def falls : OracleBlocks.Op → Bool
  | .ltJump _ _ _ | .jump _ => false
  | _ => true

private theorem nextpc {op : OracleBlocks.Op} (h : falls op=true) (m f s) :
    (op.eval m f s).pc=s.pc+op.code.length := by
  cases op <;> simp_all [falls,OracleBlocks.Op.code,OracleBlocks.Op.eval,NState.put]
  cases s.input <;> rfl

private def Linear : List OracleBlocks.Op → Prop
  | [] | [_] => True
  | op::q::qs => (falls op=true) ∧ Linear (q::qs)

private def tickCount (ops : List OracleBlocks.Op) : ℕ := (ops.map (fun op => op.code.length)).sum

private theorem pathBB {w m : ℕ} {f : ℕ → ℕ → ℕ} (ops : List OracleBlocks.Op) (s : NState)
    (link : Linked s.pc ops) (valid : AllValid w m f s ops) (lin : Linear ops) :
    MachinePath w m f s (BProc m f s ops) (tickCount ops) := by
  induction ops generalizing s with
  | nil => exact fun _ _ h => ⟨h,rfl⟩
  | cons op ops ih =>
    have step1 : MachinePath w m f s (op.eval m f s) op.code.length :=
      fun ω a enc => block_step balancedOracleProgram ω m f s a op (fun i hi => link.1 ⟨i,hi⟩) enc valid.1
    cases ops with
    | nil => simpa [BProc,tickCount] using step1
    | cons q qs =>
      have pc := nextpc lin.1 m f s
      have tail := ih (op.eval m f s) (pc ▸ link.2) valid.2 lin.2
      exact pathTrans step1 tail

private def bb163 : List OracleBlocks.Op := [.add 22 12 0,.write 0,.write 16]
private theorem path163 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=163) (valid : AllValid w m f s bb163) :
    MachinePath w m f s (BProc m f s bb163) 3 := by
  apply pathBB
  · rw [pc]
    simp only [bb163,Linked]
    decide
  · exact valid
  · simp [bb163,Linear,falls]

private def bb166 : List OracleBlocks.Op := [.ltJump 0 14 169]
private theorem path166 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=166) (valid : AllValid w m f s bb166) :
    MachinePath w m f s (BProc m f s bb166) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb166,Linked]
    decide
  · exact valid
  · simp [bb166,Linear,falls]

private def bb168 : List OracleBlocks.Op := [.jump 177]
private theorem path168 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=168) (valid : AllValid w m f s bb168) :
    MachinePath w m f s (BProc m f s bb168) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb168,Linked]
    decide
  · exact valid
  · simp [bb168,Linear,falls]

private def bb169 : List OracleBlocks.Op := [.sub 2 14 1,.add 25 17 14,.load 21 25,.write 2,.write 21,.add 25 18 14,.load 14 25,.jump 166]
private theorem path169 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=169) (valid : AllValid w m f s bb169) :
    MachinePath w m f s (BProc m f s bb169) 8 := by
  apply pathBB
  · rw [pc]
    simp only [bb169,Linked]
    decide
  · exact valid
  · simp [bb169,Linear,falls]

private def bb177 : List OracleBlocks.Op := [.ltJump 0 13 182]
private theorem path177 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=177) (valid : AllValid w m f s bb177) :
    MachinePath w m f s (BProc m f s bb177) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb177,Linked]
    decide
  · exact valid
  · simp [bb177,Linear,falls]

private def bb179 : List OracleBlocks.Op := [.ltJump 0 12 190]
private theorem path179 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=179) (valid : AllValid w m f s bb179) :
    MachinePath w m f s (BProc m f s bb179) 2 := by
  apply pathBB
  · rw [pc]
    simp only [bb179,Linked]
    decide
  · exact valid
  · simp [bb179,Linear,falls]

private def bb181 : List OracleBlocks.Op := [.jump 194]
private theorem path181 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=181) (valid : AllValid w m f s bb181) :
    MachinePath w m f s (BProc m f s bb181) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb181,Linked]
    decide
  · exact valid
  · simp [bb181,Linear,falls]

private def bb182 : List OracleBlocks.Op := [.sub 2 13 1,.add 25 17 13,.load 21 25,.write 2,.write 21,.add 25 18 13,.load 13 25,.jump 177]
private theorem path182 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=182) (valid : AllValid w m f s bb182) :
    MachinePath w m f s (BProc m f s bb182) 8 := by
  apply pathBB
  · rw [pc]
    simp only [bb182,Linked]
    decide
  · exact valid
  · simp [bb182,Linear,falls]

private def bb190 : List OracleBlocks.Op := [.sub 12 12 1,.add 25 20 12,.load 13 25,.jump 177]
private theorem path190 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=190) (valid : AllValid w m f s bb190) :
    MachinePath w m f s (BProc m f s bb190) 4 := by
  apply pathBB
  · rw [pc]
    simp only [bb190,Linked]
    decide
  · exact valid
  · simp [bb190,Linear,falls]

private def bb194 : List OracleBlocks.Op := [.write 22]
private theorem path194 {w m : ℕ} {f : ℕ → ℕ → ℕ} {s : NState}
    (pc : s.pc=194) (valid : AllValid w m f s bb194) :
    MachinePath w m f s (BProc m f s bb194) 1 := by
  apply pathBB
  · rw [pc]
    simp only [bb194,Linked]
    decide
  · exact valid
  · simp [bb194,Linear,falls]

private def intervalWords (xs : List (ℕ × ℕ)) := xs.flatMap (fun x => [x.1,x.2])

private theorem large_visible {r : ℕ} (h : 32 ≤ r) : Visible r := by unfold Visible; omega

private theorem walk14 {w m : ℕ} (f : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (R N : ℕ)
    (rbase : 32 ≤ R) (nbase : 32 ≤ N) (capR : R+m < 2^(w-1)) (capN : N+m < 2^(w-1))
    (p : ℕ) (L : List (ℕ × ℕ)) (chain : BucketChain M R N m p L) (s : NState)
    (pc : s.pc=166) (zero : s.mem 0=0) (one : s.mem 1=1) (head : s.mem 14=p)
    (rc : s.mem 17=R) (nc : s.mem 18=N) (heap : ∀ i, 32 ≤ i → s.mem i=M i) :
    ∃ t, MachinePath w m f s t (10*L.length+2) ∧ t.pc=168 ∧ t.mem 14=0 ∧
      t.output=s.output++intervalWords L ∧ t.input=s.input ∧ t.calls=s.calls ∧
      (∀ i, i≠14 → i≠2 → i≠21 → i≠25 → t.mem i=s.mem i) := by
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  induction chain generalizing s with
  | nil =>
    let t := BProc m f s bb166
    have path : MachinePath w m f s t 2 := path166 pc (by simp [AllValid,bb166,OracleBlocks.Op.Valid,Visible,zero,head])
    refine ⟨t,path,?_,head,by simp [t,BProc,bb166,OracleBlocks.Op.eval,intervalWords],rfl,rfl,fun _ _ _ _ _ => rfl⟩
    simp [t,BProc,bb166,OracleBlocks.Op.eval,zero,head,pc]
  | @cons l r xs lt le endpoint tail ih =>
    let a := BProc m f s bb166
    let b := BProc m f a bb169
    have pathA : MachinePath w m f s a 2 := path166 pc (by simp [AllValid,bb166,OracleBlocks.Op.Valid,Visible,zero,head]; omega)
    have apc : a.pc=169 := by simp [a,BProc,bb166,OracleBlocks.Op.eval,zero,head]
    have rightAddr : 32 ≤ R+(l+1) := by omega
    have nextAddr : 32 ≤ N+(l+1) := by omega
    have hp : l+1 ≤ m := by omega
    have er : s.mem (R+(l+1))=r := (heap _ rightAddr).trans endpoint
    have en : s.mem (N+(l+1))=M (N+(l+1)) := heap _ nextAddr
    have keep (i : ℕ) (h : 32 ≤ i) : i≠2 ∧ i≠21 ∧ i≠25 ∧ i≠14 := by omega
    have vR := large_visible rightAddr
    have vN := large_visible nextAddr
    have neR := keep _ rightAddr
    have neN := keep _ nextAddr
    have va : AllValid w m f a bb169 := by
      change AllValid w m f {s with pc:=_} bb169
      simp [AllValid,bb169,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,one,head,rc,nc,
        Function.update_of_ne,neR.1,neR.2.1,neR.2.2.1,neN.1,neN.2.1,neN.2.2.1,
        er,Visible] <;> omega
    have pathB : MachinePath w m f a b 8 := path169 apc va
    have same : ∀ i, i≠14 → i≠2 → i≠21 → i≠25 → b.mem i=s.mem i := by
      intro i h1 h2 h3 h4
      simp [b,BProc,bb169,OracleBlocks.Op.eval,NState.put,List.foldl_cons,List.foldl_nil,Function.update_of_ne,h1,h2,h3,h4,a,bb166]
    have hb : b.mem 14=M (N+(l+1)) := by
      simp [b,BProc,bb169,OracleBlocks.Op.eval,NState.put,List.foldl_cons,List.foldl_nil,a,bb166,one,head,nc,Function.update_of_ne,neN.1,neN.2.1,neN.2.2.1,en]
    have ob : b.output=s.output++[l,r] := by
      simp [b,BProc,bb169,OracleBlocks.Op.eval,NState.put,List.foldl_cons,List.foldl_nil,a,bb166,one,head,rc,Function.update_of_ne,neR.1,neR.2.1,neR.2.2.1,er,List.append_assoc]
    obtain ⟨t,pt,ptpc,pthead,ot,it,ct,ft⟩ := ih b rfl ((same 0 (by decide) (by decide) (by decide) (by decide)).trans zero)
      ((same 1 (by decide) (by decide) (by decide) (by decide)).trans one) hb
      ((same 17 (by decide) (by decide) (by decide) (by decide)).trans rc)
      ((same 18 (by decide) (by decide) (by decide) (by decide)).trans nc)
      (fun i hi => (same i (by omega) (by omega) (by omega) (by omega)).trans (heap i hi))
    have full := pathTrans (pathTrans pathA pathB) pt
    have cost : 2+8+(10*xs.length+2)=10*(((l,r)::xs).length)+2 := by simp; omega
    refine ⟨t,cost ▸ full,ptpc,pthead,?_,it,ct,fun i h1 h2 h3 h4 => (ft i h1 h2 h3 h4).trans (same i h1 h2 h3 h4)⟩
    rw [ot,ob]
    simp [intervalWords,List.append_assoc]

private theorem walk13 {w m : ℕ} (f : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (R N : ℕ)
    (rbase : 32 ≤ R) (nbase : 32 ≤ N) (capR : R+m < 2^(w-1)) (capN : N+m < 2^(w-1))
    (p : ℕ) (L : List (ℕ × ℕ)) (chain : BucketChain M R N m p L) (s : NState)
    (pc : s.pc=177) (zero : s.mem 0=0) (one : s.mem 1=1) (head : s.mem 13=p)
    (rc : s.mem 17=R) (nc : s.mem 18=N) (heap : ∀ i, 32 ≤ i → s.mem i=M i) :
    ∃ t, MachinePath w m f s t (10*L.length+2) ∧ t.pc=179 ∧ t.mem 13=0 ∧
      t.output=s.output++intervalWords L ∧ t.input=s.input ∧ t.calls=s.calls ∧
      (∀ i, i≠13 → i≠2 → i≠21 → i≠25 → t.mem i=s.mem i) := by
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  induction chain generalizing s with
  | nil =>
    let t := BProc m f s bb177
    have path : MachinePath w m f s t 2 := path177 pc (by simp [AllValid,bb177,OracleBlocks.Op.Valid,Visible,zero,head])
    refine ⟨t,path,?_,head,by simp [t,BProc,bb177,OracleBlocks.Op.eval,intervalWords],rfl,rfl,fun _ _ _ _ _ => rfl⟩
    simp [t,BProc,bb177,OracleBlocks.Op.eval,zero,head,pc]
  | @cons l r xs lt le endpoint tail ih =>
    let a := BProc m f s bb177
    let b := BProc m f a bb182
    have pathA : MachinePath w m f s a 2 := path177 pc (by simp [AllValid,bb177,OracleBlocks.Op.Valid,Visible,zero,head]; omega)
    have apc : a.pc=182 := by simp [a,BProc,bb177,OracleBlocks.Op.eval,zero,head]
    have rightAddr : 32 ≤ R+(l+1) := by omega
    have nextAddr : 32 ≤ N+(l+1) := by omega
    have hp : l+1 ≤ m := by omega
    have er : s.mem (R+(l+1))=r := (heap _ rightAddr).trans endpoint
    have en : s.mem (N+(l+1))=M (N+(l+1)) := heap _ nextAddr
    have keep (i : ℕ) (h : 32 ≤ i) : i≠2 ∧ i≠21 ∧ i≠25 ∧ i≠13 := by omega
    have vR := large_visible rightAddr
    have vN := large_visible nextAddr
    have neR := keep _ rightAddr
    have neN := keep _ nextAddr
    have va : AllValid w m f a bb182 := by
      change AllValid w m f {s with pc:=_} bb182
      simp [AllValid,bb182,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,one,head,rc,nc,
        Function.update_of_ne,neR.1,neR.2.1,neR.2.2.1,neN.1,neN.2.1,neN.2.2.1,
        er,Visible] <;> omega
    have pathB : MachinePath w m f a b 8 := path182 apc va
    have same : ∀ i, i≠13 → i≠2 → i≠21 → i≠25 → b.mem i=s.mem i := by
      intro i h1 h2 h3 h4
      simp [b,BProc,bb182,OracleBlocks.Op.eval,NState.put,List.foldl_cons,List.foldl_nil,Function.update_of_ne,h1,h2,h3,h4,a,bb177]
    have hb : b.mem 13=M (N+(l+1)) := by
      simp [b,BProc,bb182,OracleBlocks.Op.eval,NState.put,List.foldl_cons,List.foldl_nil,a,bb177,one,head,nc,Function.update_of_ne,neN.1,neN.2.1,neN.2.2.1,en]
    have ob : b.output=s.output++[l,r] := by
      simp [b,BProc,bb182,OracleBlocks.Op.eval,NState.put,List.foldl_cons,List.foldl_nil,a,bb177,one,head,rc,Function.update_of_ne,neR.1,neR.2.1,neR.2.2.1,er,List.append_assoc]
    obtain ⟨t,pt,ptpc,pthead,ot,it,ct,ft⟩ := ih b rfl ((same 0 (by decide) (by decide) (by decide) (by decide)).trans zero)
      ((same 1 (by decide) (by decide) (by decide) (by decide)).trans one) hb
      ((same 17 (by decide) (by decide) (by decide) (by decide)).trans rc)
      ((same 18 (by decide) (by decide) (by decide) (by decide)).trans nc)
      (fun i hi => (same i (by omega) (by omega) (by omega) (by omega)).trans (heap i hi))
    have full := pathTrans (pathTrans pathA pathB) pt
    have cost : 2+8+(10*xs.length+2)=10*(((l,r)::xs).length)+2 := by simp; omega
    refine ⟨t,cost ▸ full,ptpc,pthead,?_,it,ct,fun i h1 h2 h3 h4 => (ft i h1 h2 h3 h4).trans (same i h1 h2 h3 h4)⟩
    rw [ot,ob]
    simp [intervalWords,List.append_assoc]

private theorem listBuckets {w m : ℕ} (f : ℕ → ℕ → ℕ) (M : ℕ → ℕ) (R N B : ℕ)
    (rbase : 32 ≤ R) (nbase : 32 ≤ N) (bbase : 32 ≤ B)
    (capR : R+m < 2^(w-1)) (capN : N+m < 2^(w-1)) (F : ℕ → List (ℕ × ℕ)) (v saved : ℕ)
    (p : ℕ) (L : List (ℕ × ℕ)) (chain : BucketChain M R N m p L) (s : NState)
    (pc : s.pc=177) (zero : s.mem 0=0) (one : s.mem 1=1) (head : s.mem 13=p)
    (rc : s.mem 17=R) (nc : s.mem 18=N) (bc : s.mem 20=B)
    (value : s.mem 12=v) (record : s.mem 22=saved)
    (capB : B+v < 2^(w-1)) (capS : saved < 2^w) (heap : ∀ i, 32 ≤ i → s.mem i=M i)
    (buckets : ∀ a < v, BucketChain M R N m (M (B+a)) (F a)) :
    ∃ t, MachinePath w m f s t (10*(L++descendingBuckets F v).length+8*v+6) ∧ t.pc=195 ∧
      t.output=s.output++intervalWords (L++descendingBuckets F v)++[saved] ∧ t.input=s.input ∧ t.calls=s.calls := by
  induction v generalizing p L s with
  | zero =>
    obtain ⟨a,stepA,pcA,_,outA,inpA,cntA,fr⟩ :=
      walk13 f M R N rbase nbase capR capN _ _ chain s pc zero one head rc nc heap
    have za := (fr 0 (by decide) (by decide) (by decide) (by decide)).trans zero
    have va := (fr 12 (by decide) (by decide) (by decide) (by decide)).trans value
    have sa := (fr 22 (by decide) (by decide) (by decide) (by decide)).trans record
    let b := BProc m f a bb179
    have stepB : MachinePath w m f a b 2 := path179 pcA (by simp [AllValid,bb179,OracleBlocks.Op.Valid,Visible,za,va])
    have pcB : b.pc=181 := by simp [b,BProc,bb179,OracleBlocks.Op.eval,va,za,pcA]
    let c := BProc m f b bb181
    have stepC : MachinePath w m f b c 1 := path181 pcB (by trivial)
    let t := BProc m f c bb194
    have sc : c.mem 22=saved := sa
    have stepD : MachinePath w m f c t 1 := path194 rfl (by simp [AllValid,bb194,OracleBlocks.Op.Valid,Visible,sc,capS])
    have total := pathTrans (pathTrans (pathTrans stepA stepB) stepC) stepD
    refine ⟨t,by simpa [descendingBuckets,Nat.add_assoc] using total,rfl,?_,inpA,cntA⟩
    change a.output++[a.mem 22]=_
    simp [outA,sa,descendingBuckets,List.append_assoc]
  | succ v ih =>
    obtain ⟨a,stepA,pcA,_,outA,inpA,cntA,fr⟩ :=
      walk13 f M R N rbase nbase capR capN _ _ chain s pc zero one head rc nc heap
    have za := (fr 0 (by decide) (by decide) (by decide) (by decide)).trans zero
    have oa := (fr 1 (by decide) (by decide) (by decide) (by decide)).trans one
    have va := (fr 12 (by decide) (by decide) (by decide) (by decide)).trans value
    have ba := (fr 20 (by decide) (by decide) (by decide) (by decide)).trans bc
    let b := BProc m f a bb179
    have stepB : MachinePath w m f a b 2 := path179 pcA (by simp [AllValid,bb179,OracleBlocks.Op.Valid,Visible,za,va]; omega)
    have pcB : b.pc=190 := by simp [b,BProc,bb179,OracleBlocks.Op.eval,va,za]
    let c := BProc m f b bb190
    have addr : 32 ≤ B+v := by omega
    have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
    have ne12 : B+v ≠ 12 := by omega
    have ne25 : B+v ≠ 25 := by omega
    have getb : a.mem (B+v)=M (B+v) := (fr _ (by omega) (by omega) (by omega) (by omega)).trans (heap _ addr)
    have stepC : MachinePath w m f b c 4 := path190 pcB (by
      simp [AllValid,bb190,OracleBlocks.Op.Valid,OracleBlocks.Op.eval,NState.put,b,BProc,bb179,Visible,va,oa,ba] <;> omega)
    have keep (i : ℕ) (h1 : i≠12) (h2 : i≠25) (h3 : i≠13) : c.mem i=a.mem i := by
      simp [c,BProc,bb190,OracleBlocks.Op.eval,NState.put,b,bb179,Function.update_of_ne,h1,h2,h3]
    have headc : c.mem 13=M (B+v) := by
      simp [c,BProc,bb190,OracleBlocks.Op.eval,NState.put,b,bb179,Function.update_of_ne,ne12,ne25,va,oa,ba,getb]
    have valuec : c.mem 12=v := by simp [c,BProc,bb190,OracleBlocks.Op.eval,NState.put,b,bb179,va,oa]
    have same (i : ℕ) (hi : i≠12 ∧ i≠13 ∧ i≠25 ∧ i≠2 ∧ i≠21) : c.mem i=s.mem i :=
      (keep i hi.1 hi.2.2.1 hi.2.1).trans (fr _ hi.2.1 hi.2.2.2.1 hi.2.2.2.2 hi.2.2.1)
    obtain ⟨t,pt,ptpc,ot,it,ct⟩ := ih _ _ (buckets v (by omega)) c rfl
      ((same 0 (by decide)).trans zero) ((same 1 (by decide)).trans one) headc
      ((same 17 (by decide)).trans rc) ((same 18 (by decide)).trans nc)
      ((same 20 (by decide)).trans bc) valuec ((same 22 (by decide)).trans record) (by omega)
      (fun i hi => (same i (by omega)).trans (heap i hi)) (fun j hj => buckets j (by omega))
    have full := pathTrans (pathTrans (pathTrans stepA stepB) stepC) pt
    refine ⟨t,?_,ptpc,?_,it.trans inpA,ct.trans cntA⟩
    · convert full using 1 <;> simp [descendingBuckets] <;> omega
    · change t.output=a.output++intervalWords (F v ++ descendingBuckets F v)++[saved] at ot
      simp [ot,outA,intervalWords,descendingBuckets,List.append_assoc]
theorem solution {w m : ℕ} (f : ℕ → ℕ → ℕ) (ω : ℕ → BitVec w) (c : DynBrooks.Config w) (cnt R N B v : ℕ)
    (held active : List (ℕ × ℕ)) (F : ℕ → List (ℕ × ℕ)) (pc : c.pc=163)
    (zero : (c.mem 0).toNat=0) (one : (c.mem 1).toNat=1)
    (rc : (c.mem 17).toNat=R) (nc : (c.mem 18).toNat=N) (bc : (c.mem 20).toNat=B)
    (value : (c.mem 12).toNat=v)
    (rbase : 32 ≤ R) (nbase : 32 ≤ N) (bbase : 32 ≤ B)
    (capR : R+m < 2^(w-1)) (capN : N+m < 2^(w-1)) (capB : B+v < 2^(w-1))
    (hheld : BucketChain (fun i => (c.mem i).toNat) R N m (c.mem 14).toNat held)
    (hactive : BucketChain (fun i => (c.mem i).toNat) R N m (c.mem 13).toNat active)
    (hb : ∀ a < v, BucketChain (fun i => (c.mem i).toNat) R N m (c.mem (B+a)).toNat (F a))
    (size : (c.mem 16).toNat=(held++active++descendingBuckets F v).length) :
    let I := held++active++descendingBuckets F v
    let T := 10*I.length+8*v+12
    let res := (oStep balancedOracleProgram ω m f)^[T] (c,cnt)
    Halted balancedOracleProgram res.1 ∧ res.2=cnt ∧ res.1.input=c.input ∧ res.1.coinPos=c.coinPos ∧
      res.1.output=c.output++[0,I.length]++(I.flatMap fun x => [x.1,x.2])++[v] := by
  let M := fun i => (c.mem i).toNat
  let s : NState := ⟨c.pc,M,c.input,c.output,cnt⟩
  have enc : Encodes (c,cnt) s := ⟨rfl,rfl,rfl,rfl,by intro i h; simp [s,M]⟩
  let a := BProc m f s bb163
  have z : s.mem 0=0 := zero
  have len : s.mem 16=(held++active++descendingBuckets F v).length := size
  have word16 : s.mem 16 < 2^w := (c.mem 16).isLt
  have phase0 : MachinePath w m f s a 3 := path163 pc (by simp [AllValid,bb163,OracleBlocks.Op.Valid,
    OracleBlocks.Op.eval,NState.put,Visible,z,word16])
  have sameA (i : ℕ) (hi : i≠22) : a.mem i=s.mem i := by
    simp [a,BProc,bb163,OracleBlocks.Op.eval,NState.put,Function.update_of_ne,hi]
  have val : s.mem 12=v := value
  have oa : a.output=s.output++[0,(held++active++descendingBuckets F v).length] := by
    simp [a,BProc,bb163,OracleBlocks.Op.eval,NState.put,z,len,List.append_assoc]
  have saved : a.mem 22=v := by simp [a,BProc,bb163,OracleBlocks.Op.eval,NState.put,z,val]
  obtain ⟨t,phase1,pct,_,ot,it,ct,fr⟩ := walk14 f M R N rbase nbase capR capN _ _ hheld a
    (by change s.pc+1+1+1=166;rw [show s.pc=163 from pc])
    ((sameA 0 (by decide)).trans zero) ((sameA 1 (by decide)).trans one) (sameA 14 (by decide))
    ((sameA 17 (by decide)).trans rc) ((sameA 18 (by decide)).trans nc)
    (fun i hi => sameA i (by omega))
  let b := BProc m f t bb168
  have phase2 : MachinePath w m f t b 1 := path168 pct (by trivial)
  have old (i : ℕ) (hi : i≠14 ∧ i≠2 ∧ i≠21 ∧ i≠25 ∧ i≠22) : b.mem i=s.mem i :=
    (fr i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1).trans (sameA i hi.2.2.2.2)
  have wide : 2^(w-1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨u,phase3,pcu,ou,iu,cu⟩ := listBuckets f M R N B rbase nbase bbase capR capN F v v _ _
    hactive b rfl ((old 0 (by decide)).trans zero) ((old 1 (by decide)).trans one) (old 13 (by decide))
    ((old 17 (by decide)).trans rc) ((old 18 (by decide)).trans nc) ((old 20 (by decide)).trans bc)
    ((old 12 (by decide)).trans val) ((fr 22 (by decide) (by decide) (by decide) (by decide)).trans saved)
    capB (by omega) (fun i hi => old i (by omega)) hb
  have total := pathTrans (pathTrans (pathTrans phase0 phase1) phase2) phase3
  have lengthEq : 3+(10*held.length+2)+1+(10*(active++descendingBuckets F v).length+8*v+6)=
      10*(held++active++descendingBuckets F v).length+8*v+12 := by simp; omega
  rw [lengthEq] at total
  obtain ⟨⟨last,iLast,oLast,nLast,_⟩,coins⟩ := total ω _ enc
  refine ⟨?_,nLast.trans (cu.trans ct),iLast.trans (iu.trans it),coins,?_⟩
  · unfold Halted
    rw [last,pcu]
    decide
  · change u.output=t.output++intervalWords (active++descendingBuckets F v)++[v] at ou
    rw [oLast,ou,ot,oa]
    simp [s,intervalWords,List.append_assoc]
