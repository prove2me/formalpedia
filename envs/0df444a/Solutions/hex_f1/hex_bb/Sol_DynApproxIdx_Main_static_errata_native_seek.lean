-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_native_seek
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T10:40:06.137251+00:00
-- url     : https://prove2.me/submissions/9035cbbf-215d-42d8-b64c-5574754a5faa

import Definitions.hex_77.hex_f9.Def_DynApproxIdx_Main_StaticRankDescent
set_option autoImplicit false
namespace DynApproxIdx.Main.MachineLemmas
variable {w : ℕ}
theorem toNat_add_of_lt (x y : BitVec w) (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem toNat_sub_of_le (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  generalize 2 ^ w = M at *
  have e : M - y.toNat + x.toNat = (x.toNat - y.toNat) + M := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem msb_false_of_lt (x : BitVec w) (h : x.toNat < 2 ^ (w-1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  exact h
end DynApproxIdx.Main.MachineLemmas
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr)
variable {w : ℕ}
theorem run_succ_apply (P : OracleProgram) (corpus : Corpus) (x : Config w) (t : ℕ) :
    run P corpus x (t+1) = run P corpus (step P corpus x) t := by
  simp only [run]; exact Function.iterate_succ_apply _ _ _
theorem step_word (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : Instr)
    (h : P[x.pc]? = some (.word i)) :
    step P corpus x = DynBrooks.step (P.map underlying) (fun _ => 0) x := by
  simp [step, h]
theorem assign_mem_self (x : Config w) (a : ℕ) (v : BitVec w) : (x.assign a v).mem a = v := by
  simp [DynBrooks.Config.assign]

theorem assign_mem_ne (x : Config w) (a b : ℕ) (v : BitVec w) (h : b ≠ a) :
    (x.assign a v).mem b = x.mem b := by
  simp [DynBrooks.Config.assign, Function.update, h]
theorem s4b_step_sub (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.sub i j k))) :
    step P corpus x = x.assign i (x.mem j - x.mem k) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_step_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.add i j k))) :
    step P corpus x = x.assign i (x.mem j + x.mem k) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_step_load (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j : ℕ)
    (h : P[x.pc]? = some (.word (.load i j))) :
    step P corpus x = x.assign i (x.mem (x.mem j).toNat) := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_step_jmp (P : OracleProgram) (corpus : Corpus) (x : Config w) (l : ℕ)
    (h : P[x.pc]? = some (.word (.jmp l))) :
    step P corpus x = { x with pc := l } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem s4b_step_bltz_taken (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = true) :
    step P corpus x = { x with pc := l } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]

theorem s4b_step_bltz_fall (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = false) :
    step P corpus x = { x with pc := x.pc + 1 } := by
  rw [step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]
theorem s4b_not_completed_at (P : OracleProgram) (z : Config w) (i : Instr)
    (hz : P[z.pc]? = some (.word i)) (hi : ∀ r, i ≠ .read r) : ¬ Completed P z := by
  rintro ⟨_, r, hr⟩
  rw [hz] at hr
  simp only [Option.some.injEq, Instruction.word.injEq] at hr
  exact hi r hr
theorem s4b_pow_half {w : ℕ} (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

theorem s4b_msb_sub_lt (a b : BitVec w) (hw : 1 ≤ w) (hab : a.toNat < b.toNat)
    (hb : b.toNat < 2 ^ (w - 1)) : (a - b).msb = true := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have h2 : 2 ^ (v + 1) = 2 * 2 ^ v := by ring
  have ha := a.isLt
  simp only [Nat.add_sub_cancel] at hb
  have e : (a - b).toNat = 2 ^ (v + 1) - b.toNat + a.toNat := by
    rw [BitVec.toNat_sub]
    apply Nat.mod_eq_of_lt
    omega
  rw [BitVec.msb_eq_decide, e]
  simp only [Nat.add_sub_cancel, decide_eq_true_eq]
  omega

theorem s4b_msb_sub_ge (a b : BitVec w) (hba : b.toNat ≤ a.toNat)
    (ha : a.toNat < 2 ^ (w - 1)) : (a - b).msb = false := by
  apply MachineLemmas.msb_false_of_lt
  rw [MachineLemmas.toNat_sub_of_le a b hba]
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting
private theorem split_spec (xs : List Item) (q : ℕ) (h : q < mass xs) :
    ∃ a t b, split xs q = (a,some t,b) ∧ xs = a ++ [t] ++ b ∧
      mass a ≤ q ∧ mass b + q < mass xs := by
  induction xs generalizing q with
  | nil => simp [mass] at h
  | cons i xs ih =>
    have m : ∀ x : Item, ∀ ys : List Item, mass (x::ys) = x.2 + mass ys :=
      fun x ys => by simp [mass]
    rw [m] at h ⊢
    by_cases hi : q < i.2
    · exact ⟨[],i,xs, by simp [split,hi], rfl, Nat.zero_le _, by omega⟩
    · obtain ⟨a,t,b,e,r,ha,hb⟩ := ih (q-i.2) (by omega)
      exact ⟨i::a,t,b,by simp [split,hi,e],by rw [r];rfl,by rw [m];omega,by omega⟩

theorem build_exact (f : ℕ) (xs : List Item) (hp : ∀ x ∈ xs, 0 < x.2)
    (h : mass xs < 2^f) (q : ℕ) :
    contents (build f xs) = xs ∧ (route q (build f xs)).steps ≤ f := by
  induction f generalizing xs with
  | zero =>
    cases xs with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons i xs =>
      have := hp i (by simp)
      simp [mass] at h
      omega
  | succ f ih =>
    by_cases he : xs = []
    · subst xs; simp [build,split,contents,route]
    have hm : 0 < mass xs := by
      cases xs with
      | nil => contradiction
      | cons i xs =>
        have := hp i (by simp)
        simp [mass]
        omega
    obtain ⟨a,t,b,e,r,ha,hb⟩ := split_spec xs (mass xs/2) (by omega)
    rw [Nat.pow_succ] at h
    obtain ⟨ea,sa⟩ := ih a (fun x hx => hp x (by rw [r];simp [hx])) (by omega)
    obtain ⟨eb,sb⟩ := ih b (fun x hx => hp x (by rw [r];simp [hx])) (by omega)
    simp only [build,e,contents,ea,eb]
    refine ⟨r.symm,?_⟩
    rw [route]
    split
    · exact Nat.succ_le_succ sa
    · split
      · exact Nat.succ_le_succ sb
      · exact Nat.succ_le_succ (Nat.zero_le _)
end DynApproxIdx.Main.WeightedGroups
namespace DynApproxIdx.Main.StaticRank
open GroupRouting WeightedGroups
theorem seek_spec (q : ℕ) (tree : Tree) :
    let g := route q tree
    let w := seek q (annotate tree)
    w.start = mass (payload g.lower) ∧ w.count = mass g.equal.toList ∧ w.steps = g.steps := by
  induction tree with
  | empty => simp [route,seek,annotate,mass,payload]
  | node a t b ih jh =>
    simp only [annotate,seek,route]
    split
    · exact ⟨ih.1,ih.2.1,congrArg Nat.succ ih.2.2⟩
    · split
      · refine ⟨?_,jh.2.1,congrArg Nat.succ jh.2.2⟩
        rw [jh.1]
        simp [mass,payload,members,Nat.add_assoc]
      · simp [mass,payload,members]
end DynApproxIdx.Main.StaticRank
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

theorem Stable.refl (x : Config w) : Stable x x := ⟨rfl,rfl,fun _ _ => rfl⟩
theorem Stable.trans {x y z : Config w} (h : Stable x y) (g : Stable y z) : Stable x z :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun j hj => (g.2.2 j hj).trans (h.2.2 j hj)⟩
theorem Stable.upd (x : Config w) (d : ℕ) (v : BitVec w) (h : ¬protectedCell d) :
    Stable x (x.assign d v) :=
  ⟨rfl,rfl,fun j hj => assign_mem_ne x d j v (by intro e;subst j;contradiction)⟩
theorem Stable.heap {x y : Config w} (h : Stable x y) {j : ℕ} (hj : 128 ≤ j) :
    y.mem j = x.mem j := h.2.2 j (by unfold protectedCell;omega)

variable {P : OracleProgram} {corpus : Corpus} {x y : Config w} {budget : ℕ} {post : Config w → Prop}

theorem stop (h : post x) : Reaches P corpus x budget post := by
  refine ⟨0,Nat.zero_le _,fun _ hj => by omega,?_,h⟩
  intro j hj
  have : j = 0 := by omega
  subst j;exact Stable.refl x
theorem Moves.push (h : Moves P corpus x y) (g : Reaches P corpus y budget post) :
    Reaches P corpus x (budget+1) post := by
  obtain ⟨t,ht,hs,ha,hp⟩ := g
  refine ⟨t+1,Nat.succ_le_succ ht,?_,?_,?_⟩
  · intro j hj
    cases j with
    | zero => exact h.2.1
    | succ j =>
      rw [run_succ_apply,h.1]
      exact hs j (by omega)
  · intro j hj
    cases j with
    | zero => exact Stable.refl x
    | succ j =>
      rw [run_succ_apply,h.1]
      exact h.2.2.trans (ha j (by omega))
  · rw [run_succ_apply,h.1];exact hp

theorem Reaches.mono {n : ℕ} (h : Reaches P corpus x n post) (h' : n ≤ budget) :
    Reaches P corpus x budget post := by
  obtain ⟨t,ht,rest⟩ := h
  exact ⟨t,ht.trans h',rest⟩

theorem loadMove (corpus : Corpus) {d i : ℕ}
    (h : P[x.pc]? = some (.word (.load d i))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem (x.mem i).toNat)) :=
  ⟨s4b_step_load P corpus x d i h,s4b_not_completed_at P x _ h (by simp), Stable.upd _ _ _ hd⟩

theorem addMove (corpus : Corpus) {d i j : ℕ}
    (h : P[x.pc]? = some (.word (.add d i j))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem i + x.mem j)) :=
  ⟨s4b_step_add P corpus x d i j h,s4b_not_completed_at P x _ h (by simp), Stable.upd _ _ _ hd⟩

theorem subMove (corpus : Corpus) {d i j : ℕ}
    (h : P[x.pc]? = some (.word (.sub d i j))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem i - x.mem j)) :=
  ⟨s4b_step_sub P corpus x d i j h,s4b_not_completed_at P x _ h (by simp), Stable.upd _ _ _ hd⟩

theorem jumpMove (corpus : Corpus) {l : ℕ} (h : P[x.pc]? = some (.word (.jmp l))) :
    Moves P corpus x {x with pc := l} :=
  ⟨s4b_step_jmp P corpus x l h,s4b_not_completed_at P x _ h (by simp),Stable.refl _⟩

theorem takeMove (corpus : Corpus) {i l : ℕ} (h : P[x.pc]? = some (.word (.bltz i l)))
    (hm : (x.mem i).msb = true) :
    Moves P corpus x {x with pc := l} :=
  ⟨s4b_step_bltz_taken P corpus x _ _ h hm,s4b_not_completed_at P x _ h (by simp),Stable.refl _⟩

theorem fallMove (corpus : Corpus) {i l : ℕ} (h : P[x.pc]? = some (.word (.bltz i l)))
    (hm : (x.mem i).msb = false) :
    Moves P corpus x {x with pc := x.pc + 1} :=
  ⟨s4b_step_bltz_fall P corpus x _ _ h hm,s4b_not_completed_at P x _ h (by simp),Stable.refl _⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

theorem Ready.after {m : ℕ → BitVec w} {q : ℕ} {x y : Config w} (r : Ready m q x)
    (h : Stable x y) : Ready m q y := by
  refine ⟨by rw [h.2.2 2 (by simp [protectedCell]),r.1],?_,?_⟩
  · intro d hd hd'
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl|rfl|rfl|rfl <;>
      rw [h.2.2 _ (by simp [protectedCell])] <;> exact r.2.1 _ hd hd'
  · intro j hj
    rw [h.heap hj,r.2.2 j hj]

variable {P : OracleProgram} {b exit : ℕ} {x : Config w}
variable {m : ℕ → BitVec w} {q p : ℕ}

theorem ptr_addr (r : Ready m q x) (hp : (x.mem 1).toNat = p) (hh : p+4 < 2^w)
    (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 4) :
    (x.mem 1 + x.mem (4+d)).toNat = p+d := by
  rw [MachineLemmas.toNat_add_of_lt _ _ (by rw [hp,r.2.1 d h1 h2];omega),hp,r.2.1 d h1 h2]

theorem read_field (corpus : Corpus) (r : Ready m q x) (hp : (x.mem 1).toNat = p)
    (h0 : 128 ≤ p) (hh : p+4 < 2^w)
    (d z : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 4) (hz : ¬protectedCell z)
    (ha : P[x.pc]? = some (.word (.add 4 1 (4+d))))
    (hl : P[x.pc+1]? = some (.word (.load z 4))) :
    ∃ y t, Moves P corpus x y ∧ Moves P corpus y t ∧
      t.pc = x.pc + 2 ∧ t.mem z = m (p+d) ∧
      (∀ j, j ≠ 4 → j ≠ z → t.mem j = x.mem j) := by
  let y := x.assign 4 (x.mem 1 + x.mem (4+d))
  have hya : Moves P corpus x y := addMove corpus ha (by simp [protectedCell])
  have hy : (y.mem 4).toNat = p+d := by
    rw [show y.mem 4 = _ from assign_mem_self x 4 _,ptr_addr r hp hh d h1 h2]
  have hl' : P[y.pc]? = some (.word (.load z 4)) := hl
  let t := y.assign z (y.mem (y.mem 4).toNat)
  have hyt : Moves P corpus y t := loadMove corpus hl' hz
  refine ⟨y,t,hya,hyt,rfl,?_,?_⟩
  · rw [show t.mem z = _ from assign_mem_self y z _,hy,(r.after hya.2.2).2.2 _ (by omega)]
  · intro j h4 hj
    rw [show t.mem j = y.mem j from assign_mem_ne y z j _ hj]
    exact assign_mem_ne x 4 j _ h4

theorem finish (corpus : Corpus) (hP : s4b_AtO P b (loop b exit)) (hpc : x.pc = b+6)
    (r : Ready m q x) (hp : (x.mem 1).toNat = p) (h0 : 128 ≤ p) (hh : p+4 < 2^w) :
    Reaches P corpus x 5 (Goal exit (m (p+1)).toNat (m (p+2)).toNat) := by
  obtain ⟨y,t,h1,h2,ht,hv,hm⟩ := read_field (P := P) corpus r hp h0 hh 1 9
    (by decide) (by decide) (by simp [protectedCell])
    (by rw [hpc];exact hP 6 (by simp [loop])) (by rw [hpc];exact hP 7 (by simp [loop]))
  have hr := (r.after h1.2.2).after h2.2.2
  have hpt : (t.mem 1).toNat = p := by rw [hm 1 (by decide) (by decide),hp]
  obtain ⟨u,v,h3,h4,hpcv,hv',hm'⟩ := read_field (P := P) corpus hr hpt h0 hh 2 10
    (by decide) (by decide) (by simp [protectedCell])
    (by rw [ht,hpc];exact hP 8 (by simp [loop])) (by rw [ht,hpc];exact hP 9 (by simp [loop]))
  have hj : P[v.pc]? = some (.word (.jmp exit)) := by
    rw [hpcv,ht,hpc]; exact hP 10 (by simp [loop])
  apply h1.push
  apply h2.push
  apply h3.push
  apply h4.push
  apply (jumpMove (x := v) corpus hj).push
  apply stop
  change exit = exit ∧ (v.mem 9).toNat = _ ∧ (v.mem 10).toNat = _
  rw [hm' 9 (by decide) (by decide),hv,hv']
  exact ⟨rfl,rfl,rfl⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

theorem descend (corpus : Corpus) (r : Ready m q x) (hp : (x.mem 1).toNat = p)
    (h0 : 128 ≤ p) (hh : p+4 < 2^w)
    (d : ℕ) (h1 : 1 ≤ d) (h2 : d ≤ 4)
    (ha : P[x.pc]? = some (.word (.add 4 1 (4+d))))
    (hl : P[x.pc+1]? = some (.word (.load 1 4)))
    (hj : P[x.pc+2]? = some (.word (.jmp b)))
    (next : ContinueAt P corpus b q (m (p+d)).toNat m n post) :
    Reaches P corpus x (n+3) post := by
  obtain ⟨y,t,ha',hl',ht,hv,_⟩ :=
    read_field (P := P) corpus r hp h0 hh d 1 h1 h2 (by simp [protectedCell]) ha hl
  have hj' := jumpMove (x := t) (P := P) (l := b) corpus (by rw [ht]; exact hj)
  apply ha'.push
  apply hl'.push
  apply hj'.push
  apply next _ rfl (((r.after ha'.2.2).after hl'.2.2).after hj'.2.2)
  exact congrArg BitVec.toNat hv

theorem go_left (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (r : Ready m q x) (hp : (x.mem 1).toNat = p)
    (h0 : 128 ≤ p) (hh : p+4 < 2^w) (hpc : x.pc = b+11)
    (next : ContinueAt P corpus b q (m (p+3)).toNat m n post) :
    Reaches P corpus x (n+3) post :=
  descend corpus r hp h0 hh 3 (by decide) (by decide)
    (by rw [hpc];exact hP 11 (by simp [loop]))
    (by rw [hpc];exact hP 12 (by simp [loop]))
    (by rw [hpc];exact hP 13 (by simp [loop])) next

theorem go_right (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (r : Ready m q x) (hp : (x.mem 1).toNat = p)
    (h0 : 128 ≤ p) (hh : p+4 < 2^w) (hpc : x.pc = b+14)
    (next : ContinueAt P corpus b q (m (p+4)).toNat m n post) :
    Reaches P corpus x (n+3) post :=
  descend corpus r hp h0 hh 4 (by decide) (by decide)
    (by rw [hpc];exact hP 14 (by simp [loop]))
    (by rw [hpc];exact hP 15 (by simp [loop]))
    (by rw [hpc];exact hP 16 (by simp [loop])) next

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

theorem compare_keys (corpus : Corpus) (hw : 1 ≤ w) (r : Ready m q x)
    (hp : (x.mem 1).toNat = p) (i j l : ℕ)
    (ha : P[x.pc]? = some (.word (.sub 4 i j)))
    (hb : P[x.pc+1]? = some (.word (.bltz 4 l)))
    (hi : (x.mem i).toNat < 2^(w-1)) (hj : (x.mem j).toNat < 2^(w-1))
    (hit : (x.mem i).toNat < (x.mem j).toNat →
      ∀ z : Config w, z.pc = l → Ready m q z → (z.mem 1).toNat = p →
        z.mem 3 = x.mem 3 → Reaches P corpus z n post)
    (miss : (x.mem j).toNat ≤ (x.mem i).toNat →
      ∀ z : Config w, z.pc = x.pc+2 → Ready m q z → (z.mem 1).toNat = p →
        z.mem 3 = x.mem 3 → Reaches P corpus z n post) :
    Reaches P corpus x (n+2) post := by
  let y := x.assign 4 (x.mem i - x.mem j)
  have hy : Moves P corpus x y := subMove corpus ha (by simp [protectedCell])
  have ha' : P[y.pc]? = some (.word (.bltz 4 l)) := hb
  have h1 : (y.mem 1).toNat = p := by rw [show y.mem 1 = x.mem 1 from assign_mem_ne x 4 1 _ (by decide),hp]
  have h3 : y.mem 3 = x.mem 3 := assign_mem_ne x 4 3 _ (by decide)
  have h4 : y.mem 4 = x.mem i - x.mem j := assign_mem_self x 4 _
  apply hy.push
  rcases lt_or_ge (x.mem i).toNat (x.mem j).toNat with h|h
  · have hy' := takeMove (x := y) corpus ha' (by rw [h4]; exact s4b_msb_sub_lt _ _ hw h hj)
    apply hy'.push
    exact hit h _ rfl ((r.after hy.2.2).after hy'.2.2) h1 h3
  · have hy' := fallMove (x := y) corpus ha' (by rw [h4]; exact s4b_msb_sub_ge _ _ h hi)
    apply hy'.push
    exact miss h _ rfl ((r.after hy.2.2).after hy'.2.2) h1 h3

theorem fetch_key (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (hpc : x.pc = b) (r : Ready m q x) (hp : (x.mem 1).toNat = p) (h0 : 128 ≤ p)
    (hit : (m p).msb = true →
      ∀ z : Config w, z.pc = b+6 → Ready m q z → (z.mem 1).toNat = p →
        Reaches P corpus z n post)
    (miss : (m p).msb = false →
      ∀ z : Config w, z.pc = b+2 → Ready m q z → (z.mem 1).toNat = p →
        z.mem 3 = m p → Reaches P corpus z n post) :
    Reaches P corpus x (n+2) post := by
  let y := x.assign 3 (x.mem (x.mem 1).toNat)
  have h1 : P[x.pc]? = some (.word (.load 3 1)) := by rw [hpc];exact hP 0 (by simp [loop])
  have hy : Moves P corpus x y := loadMove corpus h1 (by simp [protectedCell])
  have h2 : P[y.pc]? = some (.word (.bltz 3 (b+6))) := by
    rw [show y.pc = x.pc+1 from rfl,hpc];exact hP 1 (by simp [loop])
  have hp' : (y.mem 1).toNat = p :=
    (congrArg BitVec.toNat (assign_mem_ne x 3 1 _ (by decide))).trans hp
  have h3 : y.mem 3 = m p := by
    rw [show y.mem 3 = _ from assign_mem_self x 3 _,hp,r.2.2 p h0]
  apply hy.push
  cases e : (m p).msb with
  | true =>
    have ht := takeMove (x := y) corpus h2 (by rw [h3,e])
    apply ht.push
    exact hit e _ rfl ((r.after hy.2.2).after ht.2.2) hp'
  | false =>
    have hf := fallMove (x := y) corpus h2 (by rw [h3,e])
    apply hf.push
    exact miss e _ (by change x.pc + 2 = _;rw [hpc]) ((r.after hy.2.2).after hf.2.2) hp' h3

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

theorem empty_record (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (h0 : 128 ≤ p) (hh : p+4 < 2^w) (he : (m p).msb = true) :
    ContinueAt P corpus b q p m 7 (Goal exit (m (p+1)).toNat (m (p+2)).toNat) := by
  intro z pc r hp
  apply fetch_key corpus hP pc r hp h0
  · intro _ y pc' r' hp'
    exact finish corpus hP pc' r' hp' h0 hh
  · intro h
    rw [he] at h
    contradiction

theorem node_step (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (hw : 1 ≤ w) (hq : q < 2^(w-1)) (h0 : 128 ≤ p) (hh : p+4 < 2^w)
    (hk : (m p).toNat < 2^(w-1)) (hn : 2 ≤ n)
    (hl : q < (m p).toNat → ContinueAt P corpus b q (m (p+3)).toNat m n post)
    (hr : (m p).toNat < q → ContinueAt P corpus b q (m (p+4)).toNat m n post)
    (he : q = (m p).toNat → post = Goal exit (m (p+1)).toNat (m (p+2)).toNat) :
    ContinueAt P corpus b q p m (n+9) post := by
  intro z pc r hp
  apply fetch_key corpus hP pc r hp h0
  · intro h
    rw [MachineLemmas.msb_false_of_lt _ hk] at h
    contradiction
  intro _ y py ry hy ky
  apply compare_keys corpus hw ry hy 2 3 (b+11)
    (by rw [py];exact hP 2 (by simp [loop])) (by rw [py];exact hP 3 (by simp [loop]))
    (by rw [ry.1];exact hq) (by rw [ky];exact hk)
  · intro h u pu ru hu _
    rw [ry.1,ky] at h
    exact (go_left corpus hP ru hu h0 hh pu (hl h)).mono (by omega)
  intro h u pu ru hu ku
  rw [ry.1,ky] at h
  rw [py] at pu
  rw [ky] at ku
  apply compare_keys corpus hw ru hu 3 2 (b+14)
    (by rw [pu];exact hP 4 (by simp [loop])) (by rw [pu];exact hP 5 (by simp [loop]))
    (by rw [ku];exact hk) (by rw [ru.1];exact hq)
  · intro h' v pv rv hv _
    rw [ru.1,ku] at h'
    exact go_right corpus hP rv hv h0 hh pv (hr h')
  intro h' v pv rv hv _
  rw [ru.1,ku] at h'
  rw [pu] at pv
  rw [he (by omega)]
  exact (finish corpus hP pv rv hv h0 hh).mono (by omega)

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

theorem seek_run (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (hw : 1 ≤ w) (hq : q < 2^(w-1)) (t : Ranked) (off : ℕ) (h : Represents m p off t) :
    ContinueAt P corpus b q p m (9*(seek q t).steps+7)
      (Goal exit (off + (seek q t).start) (seek q t).count) := by
  induction t generalizing p off with
  | empty =>
    obtain ⟨h0,hh,he,hs,hc⟩ := h
    have hg := empty_record (q := q) corpus hP h0 hh he
    rw [hs,hc] at hg
    exact hg
  | node a l i c ia ic =>
    obtain ⟨h0,hh,hk,hb,hs,hc,ha,hc'⟩ := h
    let d := if q < i.1 then (seek q a).steps else if i.1 < q then (seek q c).steps else 0
    have eq : (seek q (.node a l i c)).steps = d + 1 := by
      dsimp [d]
      rw [seek]
      split <;> simp_all only [if_pos,if_neg] <;> split <;> rfl
    rw [eq,show 9*(d+1)+7 = 9*d+7+9 by omega]
    apply node_step corpus hP hw hq h0 hh (by rw [hk];exact hb) (by omega)
    · intro h1
      rw [hk] at h1
      simp only [d,seek,if_pos h1]
      exact ia off ha
    · intro h2
      rw [hk] at h2
      simp only [d,seek,if_neg (not_lt.mpr h2.le),if_pos h2,Nat.add_assoc]
      simpa only [Nat.add_assoc] using ic _ hc'
    · intro h3
      rw [hk] at h3
      simp [h3,seek,hs,hc]

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}

theorem slots_pos (t : Ranked) : 5 ≤ slots t := by cases t <;> simp [slots] <;> omega

theorem image_size (w p off : ℕ) (t : Ranked) : (image w p off t).length = slots t := by
  induction t generalizing p off with
  | empty => rfl
  | node a l i c ia ic =>
    rw [image,List.length_append,List.length_append,ia,ic];rfl

theorem tree_slots (t : WeightedGroups.Tree) :
    slots (annotate t) = 10 * (WeightedGroups.contents t).length + 5 := by
  induction t with
  | empty => rfl
  | node a i c ia ic =>
    simp only [annotate,slots,WeightedGroups.contents,List.length_append,List.length_cons,
      List.length_nil,ia,ic]
    omega

theorem Tape.split {xs ys : List ℕ} (h : Tape m p (xs++ys)) :
    Tape m p xs ∧ Tape m (p+xs.length) ys := by
  constructor
  · intro i hi
    exact (h i (by simp;omega)).trans (List.getElem_append_left hi)
  · intro i hi
    have hm := h (xs.length+i) (by simp;omega)
    rw [List.getElem_append_right (by omega),← Nat.add_assoc] at hm
    simpa only [Nat.add_sub_cancel_left] using hm

theorem key_msb (_hw : 1 ≤ w) (v : BitVec w) (hv : v.toNat = 2^(w-1)) : v.msb = true := by
  rw [BitVec.msb_eq_decide,hv]
  simp

theorem image_rep (t : Ranked) (off : ℕ) (hw : 1 ≤ w)
    (hp : 128 ≤ p) (hs : p + slots t ≤ 2^w) (hk : SmallKeys w t)
    (hx : Tape m p (image w p off t)) : Represents m p off t := by
  induction t generalizing p off with
  | empty =>
    rw [slots] at hs
    rw [image] at hx
    exact ⟨hp,by omega,key_msb hw _ (hx 0 (by simp)),hx 1 (by simp),hx 2 (by simp)⟩
  | node a l i c ia ic =>
    rw [slots] at hs
    rw [image] at hx
    obtain ⟨hl,hr⟩ := hx.split
    obtain ⟨hdr,ha⟩ := hl.split
    rw [List.length_append,image_size,← Nat.add_assoc] at hr
    obtain ⟨ht,hka,hkc⟩ := hk
    refine ⟨hp,by omega,hdr 0 (by simp),ht,hdr 1 (by simp),hdr 2 (by simp),?_,?_⟩
    · rw [hdr 3 (by simp)]
      exact ia off (by simp;omega) (by simp;omega) hka ha
    · rw [hdr 4 (by simp)]
      exact ic _ (by simp;omega) (by simp;omega) hkc hr

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
open WeightedGroups

theorem low_keys (t : Tree) (h : ∀ i ∈ contents t, i.1 < 2^(w-1)) :
    SmallKeys w (annotate t) := by
  induction t with
  | empty => trivial
  | node a i c ia ic =>
    refine ⟨h i (by simp [contents]),ia ?_,ic ?_⟩ <;> intro j hj <;> exact h j (by simp [contents,hj])

theorem image_bounded (t : Tree) (off : ℕ) (hw : 1 ≤ w)
    (hs : p + slots (annotate t) ≤ 2^w)
    (hm : off + mass (contents t) < 2^w) (hk : SmallKeys w (annotate t)) :
    ∀ v ∈ image w p off (annotate t), v < 2^w := by
  induction t generalizing p off with
  | empty =>
    intro v hv
    have h := s4b_pow_half hw
    simp [annotate,image] at hv
    rcases hv with rfl|rfl|rfl <;> omega
  | node a i c ia ic =>
    rw [annotate,slots] at hs
    rw [show mass (contents (.node a i c)) =
      mass (contents a) + i.2 + mass (contents c) by simp [mass,contents,Nat.add_assoc]] at hm
    obtain ⟨hi,hka,hkc⟩ := hk
    have hsa := slots_pos (annotate a)
    have hsc := slots_pos (annotate c)
    have hlo := ia (p := p+5) off (by omega) (by omega) hka
    have hup := ic (p := p+5+slots (annotate a)) (off + mass (contents a) + i.2)
      (by omega) (by omega) hkc
    intro v hv
    rw [annotate,image,List.mem_append,List.mem_append] at hv
    rcases hv with (hdr|ha)|hc
    · have := s4b_pow_half hw
      simp at hdr
      rcases hdr with rfl|rfl|rfl|rfl|rfl <;> omega
    · exact hlo _ ha
    · exact hup _ hc

theorem install_tape (m : ℕ → BitVec w) (p : ℕ) (xs : List ℕ) (h : ∀ v ∈ xs, v < 2^w) :
    Tape (install m p xs) p xs := by
  intro i hi
  simp [install,hi,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))]

theorem install_frame (m : ℕ → BitVec w) (p : ℕ) (xs : List ℕ)
    (j : ℕ) (h : j < p ∨ p+xs.length ≤ j) : install m p xs j = m j := by
  unfold install
  split
  · rw [dif_neg (by omega)]
  · rfl

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
variable {P : OracleProgram} {x : Config w} {m : ℕ → BitVec w}
variable {p b exit q n : ℕ} {post : Config w → Prop}
open WeightedGroups

theorem tree_complete (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2) :
    contents (treeOf xs) = xs ∧ ∀ q, (seek q (annotate (treeOf xs))).steps ≤ (Nat.log 2 (mass xs)+1) := by
  have h := fun q => build_exact ((Nat.log 2 (mass xs)+1)) xs hp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) q
  refine ⟨(h 0).1,?_⟩
  intro q
  exact (seek_spec q (treeOf xs)).2.2.le.trans (h q).2

theorem length_le_mass (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2) :
    xs.length ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    have hx := ih (fun j hj => hp j (by simp [hj]))
    have hi := hp i (by simp)
    rw [List.length_cons,show mass (i::xs) = i.2 + mass xs by simp [mass]]
    omega

theorem tape_size (w p off : ℕ) (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2) :
    (tapeOf w p off xs).length = 10*xs.length+5 ∧ (tapeOf w p off xs).length ≤ 10*mass xs+5 := by
  rw [tapeOf,image_size,tree_slots,(tree_complete xs hp).1]
  have := length_le_mass xs hp
  omega

theorem native_seek (corpus : Corpus) (hP : s4b_AtO P b (loop b exit))
    (xs : List Item) (off : ℕ) (hw : 1 ≤ w) (hp : 128 ≤ p)
    (hs : p + (10*xs.length+5) ≤ 2^w) (hm : off + mass xs < 2^w)
    (hpos : ∀ i ∈ xs, 0 < i.2) (hkey : ∀ i ∈ xs, i.1 < 2^(w-1)) :
    let data := tapeOf w p off xs
    data.length = 10*xs.length+5 ∧ data.length ≤ 10*mass xs+5 ∧
      (∀ mem : ℕ → BitVec w, Tape (install mem p data) p data ∧
        ∀ j, j < p ∨ p + data.length ≤ j → install mem p data j = mem j) ∧
      ∀ m : ℕ → BitVec w, Tape m p data → ∀ q < 2^(w-1),
        let ans := seek q (annotate (treeOf xs))
        ans.steps ≤ (Nat.log 2 (mass xs)+1) ∧
          ContinueAt P corpus b q p m (9*ans.steps+7) (Goal exit (off+ans.start) ans.count) := by
  intro data
  have ts := tape_size w p off xs hpos
  have ht := tree_complete xs hpos
  have hk : SmallKeys w (annotate (treeOf xs)) := low_keys _ (by rw [ht.1]; exact hkey)
  have hlen : p + slots (annotate (treeOf xs)) ≤ 2^w := by
    rw [tree_slots,ht.1];exact hs
  refine ⟨ts.1,ts.2,?_,?_⟩
  · intro mem
    exact ⟨install_tape _ _ _ (image_bounded _ off hw hlen (by rw [ht.1];exact hm) hk),
      install_frame _ _ _⟩
  · intro m hx q hq ans
    exact ⟨ht.2 q,seek_run corpus hP hw hq _ _ (image_rep _ _ hw hp hlen hk hx)⟩

theorem code_segment (before after : OracleProgram) (exit : ℕ) :
    s4b_AtO (before ++ (loop before.length exit).map Instruction.word ++ after)
      before.length (loop before.length exit) := by
  intro i hi
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

theorem solution :
  (∀ (before after : OracleProgram) (exit : ℕ),
    s4b_AtO (before ++ (loop before.length exit).map Instruction.word ++ after)
      before.length (loop before.length exit)) ∧
  (∀ (P : OracleProgram) (corpus : Corpus) (b exit : ℕ),
    s4b_AtO P b (loop b exit) → ∀ (xs : List Item) (w p off : ℕ),
    1 ≤ w → 128 ≤ p → p + (10*xs.length+5) ≤ 2^w → off + mass xs < 2^w →
    (∀ i ∈ xs, 0 < i.2) → (∀ i ∈ xs, i.1 < 2^(w-1)) →
    let data := tapeOf w p off xs
    data.length = 10*xs.length+5 ∧ data.length ≤ 10*mass xs+5 ∧
      (∀ mem : ℕ → BitVec w, Tape (install mem p data) p data ∧
        ∀ j, j < p ∨ p + data.length ≤ j → install mem p data j = mem j) ∧
      ∀ m : ℕ → BitVec w, Tape m p data → ∀ q < 2^(w-1),
        let ans := seek q (annotate (treeOf xs))
        ans.steps ≤ Nat.log 2 (mass xs)+1 ∧
          ContinueAt P corpus b q p m (9*ans.steps+7) (Goal exit (off+ans.start) ans.count)) := by
  refine ⟨code_segment,?_⟩
  intro P corpus b exit code xs w p off hw hp hs hm hpos hkey
  exact native_seek corpus code xs off hw hp hs hm hpos hkey
