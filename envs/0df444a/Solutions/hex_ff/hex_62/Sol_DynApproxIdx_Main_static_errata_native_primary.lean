-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_native_primary
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T10:49:51.143514+00:00
-- url     : https://prove2.me/submissions/36be15ac-c372-4599-99b9-12bf4d136787

import Definitions.hex_d3.hex_94.Def_DynApproxIdx_Main_StaticDirectOutput
import Theorems.hex_f1.hex_bb.Thm_DynApproxIdx_Main_static_errata_native_seek
set_option autoImplicit false
namespace DynApproxIdx.Main.MachineLemmas
variable {w : ℕ}
theorem direct_toNat_add_of_lt (x y : BitVec w) (h : x.toNat + y.toNat < 2 ^ w) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem direct_toNat_sub_of_le (x y : BitVec w) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat := by
  rw [BitVec.toNat_sub]
  have hx := x.isLt
  have hy := y.isLt
  generalize 2 ^ w = M at *
  have e : M - y.toNat + x.toNat = (x.toNat - y.toNat) + M := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem direct_msb_false_of_lt (x : BitVec w) (h : x.toNat < 2 ^ (w-1)) : x.msb = false := by
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  exact h
end DynApproxIdx.Main.MachineLemmas
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr)
variable {w : ℕ}
theorem direct_run_succ_apply (P : OracleProgram) (corpus : Corpus) (x : Config w) (t : ℕ) :
    run P corpus x (t+1) = run P corpus (step P corpus x) t := by
  simp only [run]; exact Function.iterate_succ_apply _ _ _
theorem direct_step_word (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : Instr)
    (h : P[x.pc]? = some (.word i)) :
    step P corpus x = DynBrooks.step (P.map underlying) (fun _ => 0) x := by
  simp [step, h]
theorem direct_assign_mem_self (x : Config w) (a : ℕ) (v : BitVec w) : (x.assign a v).mem a = v := by
  simp [DynBrooks.Config.assign]

theorem direct_assign_mem_ne (x : Config w) (a b : ℕ) (v : BitVec w) (h : b ≠ a) :
    (x.assign a v).mem b = x.mem b := by
  simp [DynBrooks.Config.assign, Function.update, h]
theorem direct_s4b_step_sub (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.sub i j k))) :
    step P corpus x = x.assign i (x.mem j - x.mem k) := by
  rw [direct_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem direct_s4b_step_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j k : ℕ)
    (h : P[x.pc]? = some (.word (.add i j k))) :
    step P corpus x = x.assign i (x.mem j + x.mem k) := by
  rw [direct_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem direct_s4b_step_load (P : OracleProgram) (corpus : Corpus) (x : Config w) (i j : ℕ)
    (h : P[x.pc]? = some (.word (.load i j))) :
    step P corpus x = x.assign i (x.mem (x.mem j).toNat) := by
  rw [direct_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem direct_s4b_step_jmp (P : OracleProgram) (corpus : Corpus) (x : Config w) (l : ℕ)
    (h : P[x.pc]? = some (.word (.jmp l))) :
    step P corpus x = { x with pc := l } := by
  rw [direct_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]

theorem direct_s4b_step_bltz_taken (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = true) :
    step P corpus x = { x with pc := l } := by
  rw [direct_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]

theorem direct_s4b_step_bltz_fall (P : OracleProgram) (corpus : Corpus) (x : Config w) (i l : ℕ)
    (h : P[x.pc]? = some (.word (.bltz i l))) (hm : (x.mem i).msb = false) :
    step P corpus x = { x with pc := x.pc + 1 } := by
  rw [direct_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying, hm]
theorem direct_s4b_not_completed_at (P : OracleProgram) (z : Config w) (i : Instr)
    (hz : P[z.pc]? = some (.word i)) (hi : ∀ r, i ≠ .read r) : ¬ Completed P z := by
  rintro ⟨_, r, hr⟩
  rw [hz] at hr
  simp only [Option.some.injEq, Instruction.word.injEq] at hr
  exact hi r hr
theorem direct_s4b_pow_half {w : ℕ} (hw : 1 ≤ w) : 2 ^ w = 2 * 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

theorem direct_s4b_msb_sub_lt (a b : BitVec w) (hw : 1 ≤ w) (hab : a.toNat < b.toNat)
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

theorem direct_s4b_msb_sub_ge (a b : BitVec w) (hba : b.toNat ≤ a.toNat)
    (ha : a.toNat < 2 ^ (w - 1)) : (a - b).msb = false := by
  apply MachineLemmas.direct_msb_false_of_lt
  rw [MachineLemmas.direct_toNat_sub_of_le a b hba]
  omega
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.WeightedGroups
open GroupRouting
private theorem direct_split_spec (xs : List Item) (q : ℕ) (h : q < mass xs) :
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

theorem direct_build_exact (f : ℕ) (xs : List Item) (hp : ∀ x ∈ xs, 0 < x.2)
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
    obtain ⟨a,t,b,e,r,ha,hb⟩ := direct_split_spec xs (mass xs/2) (by omega)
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
theorem direct_seek_spec (q : ℕ) (tree : Tree) :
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

theorem Stable.direct_refl (x : Config w) : Stable x x := ⟨rfl,rfl,fun _ _ => rfl⟩
theorem Stable.direct_upd (x : Config w) (d : ℕ) (v : BitVec w) (h : ¬protectedCell d) :
    Stable x (x.assign d v) :=
  ⟨rfl,rfl,fun j hj => direct_assign_mem_ne x d j v (by intro e;subst j;contradiction)⟩
variable {P : OracleProgram} {corpus : Corpus} {x y : Config w} {budget : ℕ} {post : Config w → Prop}
theorem direct_addMove (corpus : Corpus) {d i j : ℕ}
    (h : P[x.pc]? = some (.word (.add d i j))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem i + x.mem j)) :=
  ⟨direct_s4b_step_add P corpus x d i j h,direct_s4b_not_completed_at P x _ h (by simp), Stable.direct_upd _ _ _ hd⟩

theorem direct_subMove (corpus : Corpus) {d i j : ℕ}
    (h : P[x.pc]? = some (.word (.sub d i j))) (hd : ¬protectedCell d) :
    Moves P corpus x (x.assign d (x.mem i - x.mem j)) :=
  ⟨direct_s4b_step_sub P corpus x d i j h,direct_s4b_not_completed_at P x _ h (by simp), Stable.direct_upd _ _ _ hd⟩

theorem direct_jumpMove (corpus : Corpus) {l : ℕ} (h : P[x.pc]? = some (.word (.jmp l))) :
    Moves P corpus x {x with pc := l} :=
  ⟨direct_s4b_step_jmp P corpus x l h,direct_s4b_not_completed_at P x _ h (by simp),Stable.direct_refl _⟩

theorem direct_takeMove (corpus : Corpus) {i l : ℕ} (h : P[x.pc]? = some (.word (.bltz i l)))
    (hm : (x.mem i).msb = true) :
    Moves P corpus x {x with pc := l} :=
  ⟨direct_s4b_step_bltz_taken P corpus x _ _ h hm,direct_s4b_not_completed_at P x _ h (by simp),Stable.direct_refl _⟩

theorem direct_fallMove (corpus : Corpus) {i l : ℕ} (h : P[x.pc]? = some (.word (.bltz i l)))
    (hm : (x.mem i).msb = false) :
    Moves P corpus x {x with pc := x.pc + 1} :=
  ⟨direct_s4b_step_bltz_fall P corpus x _ _ h hm,direct_s4b_not_completed_at P x _ h (by simp),Stable.direct_refl _⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open WeightedGroups StaticRank
theorem direct_tree_complete (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2) :
    contents (treeOf xs) = xs ∧ ∀ q, (seek q (annotate (treeOf xs))).steps ≤ (Nat.log 2 (mass xs)+1) := by
  have h := fun q => direct_build_exact ((Nat.log 2 (mass xs)+1)) xs hp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) q
  refine ⟨(h 0).1,?_⟩
  intro q
  exact (direct_seek_spec q (treeOf xs)).2.2.le.trans (h q).2
theorem direct_length_le_mass (xs : List Item) (hp : ∀ i ∈ xs, 0 < i.2) :
    xs.length ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    have hx := ih (fun j hj => hp j (by simp [hj]))
    have hi := hp i (by simp)
    rw [List.length_cons,show mass (i::xs) = i.2 + mass xs by simp [mass]]
    omega
end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynBrooks (Config Instr)
open PairedStaticRectangles (Interval)
variable {w : ℕ}
theorem run_add (P : OracleProgram) (corpus : Corpus) (x : Config w) (m n : ℕ) :
    run P corpus x (m + n) = run P corpus (run P corpus x n) m := by
  simp only [run]; exact Function.iterate_add_apply _ _ _ _
theorem Silent.add {P : OracleProgram} {corpus : Corpus} {x : Config w} {m n : ℕ}
    (hm : Silent P corpus x m) (hn : Silent P corpus (run P corpus x m) n) :
    Silent P corpus x (m + n) := by
  intro j hj
  by_cases hjm : j < m
  · exact hm j hjm
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + m := ⟨j - m, by omega⟩
    rw [run_add]
    exact hn j' (by omega)
theorem s4b_step_write (P : OracleProgram) (corpus : Corpus) (x : Config w) (i : ℕ)
    (h : P[x.pc]? = some (.word (.write i))) :
    step P corpus x = { x with pc := x.pc + 1, output := x.output ++ [(x.mem i).toNat] } := by
  rw [direct_step_word P corpus x _ h]
  simp [DynBrooks.step, List.getElem?_map, h, underlying]
theorem s4b_encode_nil : encode [] = [] := by simp [encode]
theorem s4b_encode_cons (q : Interval) (rs : List Interval) :
    encode (q :: rs) = q.1 :: q.2 :: encode rs := by simp [encode]
theorem s4b_encode_append (a b : List Interval) : encode (a ++ b) = encode a ++ encode b := by
  simp [encode]
end DynApproxIdx.Main.StaticErrataOracleIndex.Native
namespace DynApproxIdx.Main.ErrataBuckets
open WeightedGroups GroupRouting
theorem gather_spec (tag : Entry → ℕ) (xs : List Entry)
    (hs : xs.Pairwise (fun x y => tag x ≤ tag y)) :
    (gather tag xs).flatMap Prod.snd = xs ∧ good tag (gather tag xs) := by
  induction xs with
  | nil => simp [gather,good]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.pairwise_cons.mp hs
    obtain ⟨e,hg⟩ := ih hxs
    rw [gather]
    cases hh : gather tag xs with
    | nil =>
      rw [hh] at e
      subst xs
      simp [good]
      exact fun _ _ h => congrArg tag h
    | cons b bs =>
      obtain ⟨j,ys⟩ := b
      rw [hh] at e hg
      obtain ⟨hp,hy⟩ := hg
      obtain ⟨ne,ty⟩ := hy (j,ys) (by simp)
      have le : tag x ≤ j := by
        cases ys with
        | nil => contradiction
        | cons y ys =>
          have := hx y (by rw [← e];simp)
          exact this.trans_eq (ty y (by simp))
      obtain ⟨hj,ht⟩ := List.pairwise_cons.mp hp
      by_cases eq : tag x = j
      · simp only [if_pos eq]
        refine ⟨by rw [← e];simp, List.pairwise_cons.mpr ⟨hj,ht⟩,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · refine ⟨by simp,?_⟩
          intro y h
          rcases List.mem_cons.mp h with rfl|h
          · exact eq
          · exact ty _ h
        · exact hy b (by simp [hb])
      · simp only [if_neg eq]
        refine ⟨by rw [← e];simp,List.pairwise_cons.mpr ⟨?_,hp⟩,?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · exact Nat.lt_of_le_of_ne le eq
          · exact Nat.lt_of_le_of_lt le (hj b hb)
        · intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · simp
          · exact hy b hb
theorem mass_weights (bs : List Bucket) : mass (weights bs) = (bs.flatMap Prod.snd).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp [mass,weights] at ih ⊢
    exact ih
end DynApproxIdx.Main.ErrataBuckets
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Fast
open WeightedGroups GroupRouting ErrataBuckets ErrataDivergence
theorem cut_left (db : List Entry) (p : Word) : cut db p ≤ (ref db).length := by
  unfold cut
  generalize ref db = r
  induction r generalizing p with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases p with
    | nil => simp [lcp]
    | cons y ys =>
      have := ih ys
      rw [lcp,List.length_cons]
      split <;> omega
theorem cut_right (db : List Entry) (p : Word) : cut db p ≤ p.length :=
  by
    unfold cut
    generalize ref db = r
    induction r generalizing p with
    | nil => simp [lcp]
    | cons x xs ih =>
      cases p with
      | nil => simp [lcp]
      | cons y ys =>
        have := ih ys
        rw [lcp,List.length_cons]
        split <;> omega
theorem infos (tag : Entry → ℕ) (db : List Entry) :
    let bs := bins tag db
    mass (weights bs) = db.length ∧ good tag bs ∧
    ∀ i ∈ weights bs, 0 < i.2 := by
  intro bs
  let cmp := fun a b : Entry => decide (tag a ≤ tag b)
  have sort : (db.mergeSort cmp).Pairwise (fun a b => tag a ≤ tag b) := by
    have h := List.pairwise_mergeSort (le := cmp)
      (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) db
    simpa only [cmp,decide_eq_true_eq] using h
  have h : bs.flatMap Prod.snd = db.mergeSort cmp ∧ good tag bs := gather_spec tag _ sort
  refine ⟨by rw [mass_weights,h.1,(List.mergeSort_perm db cmp).length_eq],h.2,?_⟩
  intro i hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  exact List.length_pos_iff.mpr (h.2.2 b hb).1
end DynApproxIdx.Main.StaticErrataOracleIndex.Fast
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

variable {P : OracleProgram} {corpus : Corpus} {K T : ℕ → Prop} {x y z : Config w}
variable {n l : ℕ} {a c : List ℕ}

theorem Sends.last (h : Sends P corpus K x y n a) :
    y.input = x.input ∧ ∀ i, K i → y.mem i = x.mem i := by
  obtain ⟨t,_,rfl,_,hh,_⟩ := h
  exact hh _ le_rfl

theorem Sends.chain (h : Sends P corpus K x y n a) (g : Sends P corpus K y z l c) :
    Sends P corpus K x z (n+l) (a++c) := by
  have h0 := h.last
  obtain ⟨u,hu,rfl,hs,hf,ho⟩ := h
  obtain ⟨v,hv,rfl,gs,gf,go⟩ := g
  refine ⟨u+v,Nat.add_le_add hu hv,?_,hs.add gs,?_,?_⟩
  · rw [Nat.add_comm,run_add]
  · intro j hj
    by_cases hj' : j ≤ u
    · exact hf j hj'
    obtain ⟨i,rfl⟩ : ∃ i, j = i+u := ⟨j-u,by omega⟩
    rw [run_add]
    have hi := gf i (by omega)
    exact ⟨hi.1.trans h0.1,fun k hk => (hi.2 k hk).trans (h0.2 k hk)⟩
  · rw [go,ho,List.append_assoc]

theorem Sends.weaken (h : Sends P corpus K x y n a) (ht : ∀ i, T i → K i) (hn : n ≤ l) :
    Sends P corpus T x y l a := by
  obtain ⟨u,hu,hr,hs,hf,ho⟩ := h
  exact ⟨u,hu.trans hn,hr,hs,fun j hj =>
    ⟨(hf j hj).1,fun i hi => (hf j hj).2 i (ht i hi)⟩,ho⟩

theorem Moves.sends (h : Moves P corpus x y) (hk : ∀ i, K i → y.mem i = x.mem i) :
    Sends P corpus K x y 1 [] := by
  refine ⟨1,le_rfl,h.1,fun j hj => ?_,?_,by rw [h.2.2.2.1,List.append_nil]⟩
  · have : j = 0 := by omega
    subst j;exact h.2.1
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
    · rw [show run P corpus x 1 = y from h.1]
      exact ⟨h.2.2.1,hk⟩

theorem Moves.protect (h : Moves P corpus x y) : Sends P corpus protectedCell x y 1 [] :=
  h.sends h.2.2.2.2

theorem Reaches.sends {post : Config w → Prop} (h : Reaches P corpus x n post) :
    ∃ y, Sends P corpus protectedCell x y n [] ∧ post y := by
  obtain ⟨t,ht,hs,hf,ho⟩ := h
  exact ⟨_,⟨t,ht,rfl,hs,fun j hj => ⟨(hf j hj).1,(hf j hj).2.2⟩,
    by rw [List.append_nil];exact (hf _ le_rfl).2.1⟩,ho⟩

theorem send_word (corpus : Corpus) (K : ℕ → Prop) {i : ℕ}
    (h : P[x.pc]? = some (.word (.write i))) :
    Sends P corpus K x {x with pc := x.pc+1, output := x.output ++ [(x.mem i).toNat]}
      1 [(x.mem i).toNat] := by
  have hs := s4b_step_write P corpus x i h
  refine ⟨1,le_rfl,hs,?_,?_,rfl⟩
  · intro j hj
    have : j = 0 := by omega
    subst j;exact direct_s4b_not_completed_at P x _ h (by simp)
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact ⟨rfl,fun _ _ => rfl⟩
    · rw [show run P corpus x 1 = step P corpus x from rfl,hs]
      exact ⟨rfl,fun _ _ => rfl⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

variable {P : OracleProgram} {corpus : Corpus} {x y : Config w}
variable {b exit lo hi : ℕ}

theorem sub_pair (corpus : Corpus) (h : P[x.pc]? = some (.word (.sub 4 lo hi))) :
    ∃ y, Sends P corpus keepPair x y 1 [] ∧ y.pc = x.pc+1 ∧ y.mem 4 = x.mem lo - x.mem hi := by
  have hm := direct_subMove (x := x) corpus h (by simp [protectedCell])
  exact ⟨_,hm.sends (fun i hi => direct_assign_mem_ne x 4 i _ hi),rfl,direct_assign_mem_self _ _ _⟩

theorem jump_pair (corpus : Corpus) (h : P[x.pc]? = some (.word (.jmp exit))) :
    Sends P corpus keepPair x {x with pc := exit} 1 [] :=
  (direct_jumpMove (x := x) corpus h).sends (fun _ _ => rfl)

theorem pair_body (corpus : Corpus) (hP : s4b_AtO P b (pairCode b exit lo hi))
    (pc : x.pc = b+3) (hlo : lo ≠ 4) (hone : (x.mem 5).toNat = 1)
    (h : (x.mem lo).toNat < (x.mem hi).toNat) :
    ∃ y, Sends P corpus keepPair x y 4 [(x.mem lo).toNat,(x.mem hi).toNat - 1] ∧ y.pc = exit := by
  have h3 : P[x.pc]? = some (.word (.sub 4 hi 5)) := by rw [pc];exact hP 3 (by simp [pairCode])
  obtain ⟨u,hu,pu,mu⟩ := sub_pair (x := x) corpus h3
  have hv : P[u.pc]? = some (.word (.write lo)) := by rw [pu,pc];exact hP 4 (by simp [pairCode])
  have hv' := send_word (x := u) corpus keepPair hv
  have ht : P[u.pc+1]? = some (.word (.write 4)) := by rw [pu,pc];exact hP 5 (by simp [pairCode])
  let v := {u with pc := u.pc+1,output := u.output ++ [(u.mem lo).toNat]}
  have ht' := send_word (x := v) corpus keepPair ht
  let t := {v with pc := v.pc+1,output := v.output ++ [(v.mem 4).toNat]}
  have hj : P[t.pc]? = some (.word (.jmp exit)) := by
    change P[u.pc+2]? = _
    rw [pu,pc];exact hP 6 (by simp [pairCode])
  have hj' := jump_pair (x := t) corpus hj
  have hlast := ((hu.chain hv').chain ht').chain hj'
  have hs : (v.mem 4).toNat = (x.mem hi).toNat - 1 := by
    change (u.mem 4).toNat = _
    rw [mu,MachineLemmas.direct_toNat_sub_of_le _ _ (by omega),hone]
  change Sends P corpus keepPair x {t with pc := exit} 4 [(u.mem lo).toNat,(v.mem 4).toNat] at hlast
  rw [hs,hu.last.2 lo hlo] at hlast
  exact ⟨_,hlast,rfl⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

variable {P : OracleProgram} {x : Config w} {b exit lo hi : ℕ}

theorem pair_run (corpus : Corpus) (hP : s4b_AtO P b (pairCode b exit lo hi))
    (pc : x.pc = b) (hw : 1 ≤ w) (hlo : lo ≠ 4) (hhi : hi ≠ 4) (hone : (x.mem 5).toNat = 1)
    (h : (x.mem lo).toNat ≤ (x.mem hi).toNat) (hs : (x.mem hi).toNat < 2^(w-1)) :
    ∃ y, Sends P corpus keepPair x y 6
      (encode (intervals (x.mem lo).toNat ((x.mem hi).toNat - (x.mem lo).toNat))) ∧
      y.pc = exit := by
  have h0 : P[x.pc]? = some (.word (.sub 4 lo hi)) := by
    rw [pc];exact hP 0 (by simp [pairCode])
  obtain ⟨u,hu,pu,mu⟩ := sub_pair (x := x) corpus h0
  have h1 : P[u.pc]? = some (.word (.bltz 4 (b+3))) := by
    rw [pu,pc];exact hP 1 (by simp [pairCode])
  rcases h.eq_or_lt with he|hlt
  · have hf := direct_fallMove (x := u) corpus h1
      (by rw [mu];exact direct_s4b_msb_sub_ge _ _ he.ge (he.trans_lt hs))
    let v := {u with pc := u.pc+1}
    have hv : Sends P corpus keepPair u v 1 [] := hf.sends (fun _ _ => rfl)
    have hj : P[v.pc]? = some (.word (.jmp exit)) := by
      change P[u.pc+1]? = _
      rw [pu,pc];exact hP 2 (by simp [pairCode])
    have hlast := (hu.chain hv).chain (jump_pair (x := v) corpus hj)
    simp only [he,Nat.sub_self,intervals,if_true,encode,List.flatMap_nil]
    exact ⟨_,hlast.weaken (fun _ hk => hk) (by decide),rfl⟩
  · have ht := direct_takeMove (x := u) corpus h1 (by rw [mu];exact direct_s4b_msb_sub_lt _ _ hw hlt hs)
    let v := {u with pc := b+3}
    have hv : Sends P corpus keepPair x v 2 [] :=
      hu.chain (ht.sends (K := keepPair) (fun _ _ => rfl))
    have h5 : (v.mem 5).toNat = 1 := by rw [hv.last.2 5 (by simp [keepPair]),hone]
    have hh : (v.mem lo).toNat < (v.mem hi).toNat := by
      rw [hv.last.2 lo hlo,hv.last.2 hi hhi]
      exact hlt
    obtain ⟨z,hz,pz⟩ := pair_body corpus hP (x := v) rfl hlo h5 hh
    rw [hv.last.2 lo hlo,hv.last.2 hi hhi] at hz
    refine ⟨z,?_,pz⟩
    rw [intervals,if_neg (by omega),s4b_encode_cons,s4b_encode_nil]
    simp only [Nat.add_sub_of_le h]
    exact hv.chain hz

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

variable {P : OracleProgram} {x : Config w} {b exit : ℕ}

theorem at_left {u v : List Instr} (h : s4b_AtO P b (u++v)) : s4b_AtO P b u := by
  intro i hi
  exact (h i (by simp;omega)).trans (by rw [List.getElem_append_left hi])

theorem at_right {u v : List Instr} (h : s4b_AtO P b (u++v)) : s4b_AtO P (b+u.length) v := by
  intro i hi
  have hx := h (u.length+i) (by simp;omega)
  rw [List.getElem_append_right (by omega),← Nat.add_assoc] at hx
  simpa only [Nat.add_sub_cancel_left] using hx

theorem both_pairs (corpus : Corpus) (hP : s4b_AtO P b (writeCode b exit))
    (pc : x.pc = b+3) (hw : 1 ≤ w) (hone : (x.mem 5).toNat = 1)
    (hl : (x.mem 9).toNat ≤ (x.mem 3).toNat) (hr : (x.mem 3).toNat ≤ (x.mem 12).toNat)
    (hs : (x.mem 12).toNat < 2^(w-1)) :
    ∃ y, Sends P corpus keepPair x y 12
      (encode (intervals (x.mem 9).toNat ((x.mem 3).toNat - (x.mem 9).toNat) ++
        intervals (x.mem 3).toNat ((x.mem 12).toNat - (x.mem 3).toNat))) ∧ y.pc = exit := by
  rw [writeCode] at hP
  have hp1 : s4b_AtO P (b+3) (pairCode (b+3) (b+10) 9 3) := at_right (at_left hP)
  have hp2 : s4b_AtO P (b+10) (pairCode (b+10) exit 3 12) := at_right hP
  obtain ⟨u,hu,pu⟩ := pair_run corpus hp1 pc hw (by decide) (by decide) hone hl (hr.trans_lt hs)
  have h5 := hu.last.2 5 (by simp [keepPair])
  have h3 := hu.last.2 3 (by simp [keepPair])
  have h12 := hu.last.2 12 (by simp [keepPair])
  obtain ⟨v,hv,pv⟩ := pair_run (x := u) corpus hp2 pu hw (by decide) (by decide)
    (by rw [h5,hone]) (by rw [h3,h12];exact hr) (by rw [h12];exact hs)
  rw [h3,h12] at hv
  rw [s4b_encode_append]
  exact ⟨_,hu.chain hv,pv⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}

variable {P : OracleProgram} {x : Config w} {b exit : ℕ}

theorem write_pairs (corpus : Corpus) (hP : s4b_AtO P b (writeCode b exit))
    (pc : x.pc = b+2) (hw : 1 ≤ w) (hone : (x.mem 5).toNat = 1)
    (hr : (x.mem 9).toNat + (x.mem 10).toNat ≤ (x.mem 12).toNat)
    (hs : (x.mem 12).toNat < 2^(w-1)) :
    ∃ y, Sends P corpus protectedCell x y 13
      (encode (intervals (x.mem 9).toNat (x.mem 10).toNat ++
        intervals ((x.mem 9).toNat + (x.mem 10).toNat)
          ((x.mem 12).toNat - ((x.mem 9).toNat + (x.mem 10).toNat)))) ∧ y.pc = exit := by
  have ha : P[x.pc]? = some (.word (.add 3 9 10)) := by
    rw [pc]; exact hP 2 (by simp [writeCode,pairCode])
  let u := x.assign 3 (x.mem 9 + x.mem 10)
  have hu : Moves P corpus x u := direct_addMove corpus ha (by simp [protectedCell])
  have h3 : (u.mem 3).toNat = (x.mem 9).toNat + (x.mem 10).toNat := by
    rw [show u.mem 3 = _ from direct_assign_mem_self x 3 _,MachineLemmas.direct_toNat_add_of_lt]
    exact hr.trans_lt (x.mem 12).isLt
  have h9 : u.mem 9 = x.mem 9 := direct_assign_mem_ne x 3 9 _ (by decide)
  have h5 : u.mem 5 = x.mem 5 := direct_assign_mem_ne x 3 5 _ (by decide)
  have h12 : u.mem 12 = x.mem 12 := direct_assign_mem_ne x 3 12 _ (by decide)
  have pu : u.pc = b+3 := by change x.pc+1 = _;rw [pc]
  obtain ⟨v,hv,pv⟩ := both_pairs (x := u) corpus hP pu hw (by rw [h5,hone])
    (by rw [h9,h3];omega) (by rw [h3,h12];exact hr) (by rw [h12];exact hs)
  rw [h9,h3,h12,Nat.add_sub_cancel_left] at hv
  exact ⟨_,hu.protect.chain (hv.weaken (fun j hj => hj.2.2.1) le_rfl),pv⟩

theorem write_run (corpus : Corpus) (hP : s4b_AtO P b (writeCode b exit))
    (pc : x.pc = b) (hw : 1 ≤ w) (hone : (x.mem 5).toNat = 1)
    (hq : (x.mem 2).toNat ≤ (x.mem 11).toNat) (hlen : (x.mem 11).toNat < 2^(w-1))
    (hr : (x.mem 9).toNat + (x.mem 10).toNat ≤ (x.mem 12).toNat)
    (hs : (x.mem 12).toNat < 2^(w-1)) :
    ∃ y, Sends P corpus protectedCell x y 15
      (encode (directRanges (x.mem 2).toNat (x.mem 11).toNat (x.mem 9).toNat
        (x.mem 10).toNat (x.mem 12).toNat)) ∧ y.pc = exit := by
  have h0 : P[x.pc]? = some (.word (.sub 4 2 11)) := by
    rw [pc];exact hP 0 (by simp [writeCode,pairCode])
  obtain ⟨u,hu,pu,mu⟩ := sub_pair (x := x) corpus h0
  have h1 : P[u.pc]? = some (.word (.bltz 4 exit)) := by
    rw [pu,pc];exact hP 1 (by simp [writeCode,pairCode])
  have hu' : Sends P corpus protectedCell x u 1 [] := hu.weaken (fun _ hj => hj.2.2.1) le_rfl
  rcases hq.eq_or_lt with he|hlt
  · have hm := direct_fallMove (x := u) corpus h1
      (by rw [mu];exact direct_s4b_msb_sub_ge _ _ he.ge (he.trans_lt hlen))
    let v := {u with pc := u.pc+1}
    have hv : Sends P corpus protectedCell x v 2 [] := hu'.chain hm.protect
    have h5 := hu.last.2 5 (by simp [keepPair])
    have h9 := hu.last.2 9 (by simp [keepPair])
    have h10 := hu.last.2 10 (by simp [keepPair])
    have h12 := hu.last.2 12 (by simp [keepPair])
    obtain ⟨z,hz,pz⟩ := write_pairs (x := v) corpus hP (by change u.pc+1 = _;rw [pu,pc]) hw
      (by change (u.mem 5).toNat = 1;rw [h5,hone]) (by dsimp [v];rw [h9,h10,h12];exact hr)
      (by dsimp [v];rw [h12];exact hs)
    dsimp only [v] at hz
    rw [h9,h10,h12] at hz
    rw [directRanges,if_pos he]
    exact ⟨z,hv.chain hz,pz⟩
  · have hm := direct_takeMove (x := u) corpus h1
      (by rw [mu];exact direct_s4b_msb_sub_lt _ _ hw hlt hlen)
    rw [directRanges,if_neg hlt.ne,s4b_encode_nil]
    exact ⟨_,(hu'.chain hm.protect).weaken (fun _ hj => hj) (by decide),rfl⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open WeightedGroups ErrataBuckets ErrataDivergence S2

theorem seek_within (q : ℕ) (t : Tree) :
    (seek q (annotate t)).start + (seek q (annotate t)).count ≤ mass (contents t) := by
  induction t with
  | empty => exact le_rfl
  | node a i c ia ic =>
    rw [show mass (contents (.node a i c)) =
      mass (contents a) + i.2 + mass (contents c) by simp [mass,contents,Nat.add_assoc]]
    simp only [annotate,seek]
    split
    · exact ia.trans (by omega)
    · split
      · dsimp only
        omega
      · exact Nat.le_add_right _ _

theorem shift_intervals (off s n : ℕ) :
    shiftBy off (intervals s n) = intervals (off+s) n := by
  by_cases hn : n = 0
  · simp [intervals,hn,shiftBy]
  · simp [intervals,hn,shiftBy]
    omega

theorem translate (db : List Entry) (pat : Word) (off : ℕ) :
    let u := seek (Fast.cut db pat) (index (Fast.groups db))
    shiftBy off (Fast.primary db pat) = directRanges (Fast.cut db pat) pat.length
      (off+u.start) u.count (off+db.length) := by
  intro u
  unfold Fast.primary directRanges
  split
  · change shiftBy off (intervals u.start u.count ++ intervals (u.start+u.count)
      (db.length-(u.start+u.count))) = _
    rw [show ∀ l r, shiftBy off (l++r) = shiftBy off l ++ shiftBy off r by
          intros;simp [shiftBy],shift_intervals,shift_intervals]
    rw [Nat.add_assoc off u.start u.count,Nat.add_sub_add_left]
  · rfl

theorem direct_embed (before after : OracleProgram) (exit : ℕ) :
    s4b_AtO (before ++ (directCode before.length exit).map Instruction.word ++ after)
      before.length (directCode before.length exit) := by
  intro i hi
  rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open WeightedGroups ErrataBuckets ErrataDivergence S2
variable {P : OracleProgram} {x : Config w} {b p exit : ℕ}

theorem item_keys (db : List Entry) (href : (Fast.ref db).length < 2^(w-1)) :
    ∀ i ∈ weights (Fast.groups db), i.1 < 2^(w-1) := by
  intro i hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hn,hs⟩ := (Fast.infos (Fast.off db) db).2.1.2 b hb
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hn
  change b.1 < _
  rw [← hs e he]
  exact (Fast.cut_left db e.2).trans_lt href

theorem direct_run (corpus : Corpus) (hP : s4b_AtO P b (directCode b exit))
    (db : List Entry) (pat : Word) (off : ℕ)
    (hw : 1 ≤ w) (hp : 128 ≤ p) (hs : p + (10*db.length+5) ≤ 2^w)
    (hbase : off + db.length < 2^(w-1))
    (hlen : pat.length < 2^(w-1)) (href : (Fast.ref db).length < 2^(w-1))
    (hpc : x.pc = b) (hr : Ready x.mem (Fast.cut db pat) x) (hptr : (x.mem 1).toNat = p)
    (h11 : (x.mem 11).toNat = pat.length) (h12 : (x.mem 12).toNat = off+db.length)
    (ht : Tape x.mem p (tapeOf w p off (weights (Fast.groups db)))) :
    ∃ y, Sends P corpus protectedCell x y (9*Fast.depth db.length+22)
      (encode (shiftBy off (Fast.primary db pat))) ∧ y.pc = exit := by
  let xs := weights (Fast.groups db)
  let q := Fast.cut db pat
  have hq : q ≤ pat.length := Fast.cut_right db pat
  have hm : mass xs = db.length := (Fast.infos (Fast.off db) db).1
  have hpos : ∀ i ∈ xs, 0 < i.2 := (Fast.infos (Fast.off db) db).2.2
  have hlen' := direct_length_le_mass xs hpos
  rw [directCode] at hP
  have hseek := at_left hP
  have hwrite : s4b_AtO P (b+17) (writeCode (b+17) exit) := at_right hP
  have hbig := direct_s4b_pow_half hw
  have hs' := DynApproxIdx.Main.static_errata_native_seek.2 P corpus b (b+17) hseek xs w p off hw hp (by omega)
    (by omega) hpos (item_keys db href)
  let u := seek q (annotate (treeOf xs))
  obtain ⟨hb,hseek'⟩ := hs'.2.2.2 x.mem ht q (hq.trans_lt hlen)
  obtain ⟨z,hz,pz,h9,h10⟩ := (hseek' x hpc hr hptr).sends
  have hz5 : (z.mem 5).toNat = 1 := by
    rw [hz.last.2 5 (by simp [protectedCell])];exact hr.2.1 1 le_rfl (by decide)
  have hz2 : (z.mem 2).toNat = q := by rw [hz.last.2 2 (by simp [protectedCell])];exact hr.1
  have hz11 : (z.mem 11).toNat = pat.length := by rw [hz.last.2 11 (by simp [protectedCell]),h11]
  have hz12 : (z.mem 12).toNat = off + db.length := by rw [hz.last.2 12 (by simp [protectedCell]),h12]
  have hi := seek_within q (treeOf xs)
  rw [(direct_tree_complete xs hpos).1,hm] at hi
  have ha : (z.mem 9).toNat + (z.mem 10).toNat ≤ (z.mem 12).toNat := by
    rw [h9,h10,hz12,Nat.add_assoc];exact Nat.add_le_add_left hi off
  obtain ⟨y,hy,py⟩ := write_run (x := z) corpus hwrite pz hw hz5
    (by rw [hz2,hz11];exact hq) (by rw [hz11];exact hlen) ha (by rw [hz12];exact hbase)
  rw [hz2,hz11,h9,h10,hz12] at hy
  rw [translate]
  rw [hm] at hb
  change _ ≤ Fast.depth db.length at hb
  exact ⟨y,(hz.chain hy).weaken (fun _ h => h) (by omega),py⟩

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

open DynApproxIdx.Main DynApproxIdx.Main.StaticErrataOracleIndex
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.StaticRank
open DynApproxIdx.Main.StaticErrataOracleIndex.Native
open DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticErrataOracleIndex.S2
open DynBrooks (Config)

theorem solution :
  (∀ (before after : OracleProgram) (exit : ℕ),
    s4b_AtO (before ++ (directCode before.length exit).map Instruction.word ++ after)
      before.length (directCode before.length exit)) ∧
  (∀ (P : OracleProgram) (corpus : Corpus) (b exit : ℕ),
    s4b_AtO P b (directCode b exit) →
    ∀ (db : List Entry) (pat : Word) (off w p : ℕ) (x : Config w),
    1 ≤ w → 128 ≤ p → p + (10*db.length+5) ≤ 2^w →
    off + db.length < 2^(w-1) → pat.length < 2^(w-1) → (Fast.ref db).length < 2^(w-1) →
    x.pc = b → Ready x.mem (Fast.cut db pat) x → (x.mem 1).toNat = p →
    (x.mem 11).toNat = pat.length → (x.mem 12).toNat = off+db.length →
    Tape x.mem p (tapeOf w p off (weights (Fast.groups db))) →
    ∃ y, Sends P corpus protectedCell x y (9*Fast.depth db.length+22)
      (encode (shiftBy off (Fast.primary db pat))) ∧ y.pc = exit) := by
  refine ⟨direct_embed,?_⟩
  intro P corpus b exit code db pat off w p x hw hp hs hb hl hr pc ready ptr len endp ht
  exact direct_run corpus code db pat off hw hp hs hb hl hr pc ready ptr len endp ht
