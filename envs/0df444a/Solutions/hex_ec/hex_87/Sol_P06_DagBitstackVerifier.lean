-- Prove2me | solution 1 for P06_DagBitstackVerifier
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:47:40.506934+00:00
-- url     : https://prove2.me/submissions/93b7a03d-3440-4ccf-adbb-5cce9ced1020

import Definitions.hex_95.hex_90.Def_P06_DagBitstackVerifierModel

namespace DAGBits
variable {n : Nat}

@[simp] theorem mem_slots (G : Graph n) (i : Fin n) : i ∈ slots G ↔ G.slot i := by
  classical
  simp [slots]

@[simp] theorem mem_picked (G : Graph n) (M : Fin n → Fin n → Prop) (v : Fin n) :
    v ∈ picked G M ↔ Pick G M v := by
  classical
  simp [picked]

theorem budget (G : Graph n) (M : Fin n → Fin n → Prop) :
    (picked G M).card ≤ (slots G).card := by
  classical
  have h : ∀ v : ↥(picked G M), ∃ a, G.slot a ∧ M a v ∧ ∀ w, M a w → w = v :=
    fun v => (mem_picked ..).mp v.property
  choose f hf using h
  let F : ↥(picked G M) → ↥(slots G) := fun v => ⟨f v, (mem_slots ..).mpr (hf v).1⟩
  have inj : Function.Injective F := by
    intro v w eq
    have e : f v = f w := congrArg Subtype.val eq
    exact Subtype.ext ((hf w).2.2 v (e ▸ (hf v).2.1))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F inj

theorem encodeSet (G : Graph n) (S : Finset (Fin n)) (h : S.card ≤ (slots G).card) :
    ∃ M, picked G M = S := by
  classical
  let f : ↥S ↪ ↥(slots G) := S.equivFin.toEmbedding.trans
    ((Fin.castLEEmb h).trans (slots G).equivFin.symm.toEmbedding)
  let M := fun a v => ∃ x : ↥S, (f x).val = a ∧ x.val = v
  refine ⟨M, ?_⟩
  ext v
  rw [mem_picked]
  constructor
  · rintro ⟨_,_,⟨x,_,rfl⟩,_⟩; exact x.property
  · intro hv
    let x : ↥S := ⟨v,hv⟩
    refine ⟨f x, (mem_slots ..).mp (f x).property, ⟨x,rfl,rfl⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact congrArg Subtype.val (f.injective (Subtype.ext hz))

theorem rising {G : Graph n} (h : Valid G) {i j : Fin n} {b : Bool}
    (e : G.edge b i j) : i < j := by
  cases b
  · exact (h.2.2.2.2 i).2.2.1.2.1 j e
  · exact (h.2.2.2.2 i).2.2.2.2.1 j e

theorem length_bound {G : Graph n} (h : Valid G) {i tr} (p : Path G i tr) :
    i.val + tr.length < n := by
  induction p with
  | stop => simp
  | step _ e _ ih => have := rising h e; simp only [List.length_cons]; omega

theorem sound {G : Graph n} {S U A B} (h : Valid G) (c : Certificate G S U A B) :
    Escapes G S := by
  have path : ∀ i, U i → ∃ tr, Path G i tr ∧ Agree S A tr := by
    suffices ∀ m : Nat, ∀ i : Fin n, n - i.val ≤ m → U i → ∃ tr, Path G i tr ∧ Agree S A tr from
      fun i => this n i (by omega)
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i hi ui
      rcases c.2 i ui with p | ⟨v,j,q,e,uj,av⟩
      · exact ⟨[], .stop p, by simp [Agree]⟩
      have := rising h e
      obtain ⟨tr,t,a⟩ := ih j (by omega) uj
      refine ⟨_, .step q e t, ?_⟩
      intro w b hw sw
      rcases List.mem_cons.mp hw with eq|ht
      · cases eq; exact av sw
      · exact a _ _ ht sw
  obtain ⟨i,ri,ui⟩ := c.1
  obtain ⟨tr,p,a⟩ := path i ui
  refine ⟨i,tr,ri,p,?_⟩
  rintro v sv ⟨f,t⟩
  exact Bool.false_ne_true ((a v false f sv).symm.trans (a v true t sv))

theorem complete {G : Graph n} {S} (e : Escapes G S) :
    ∃ U A B, Certificate G S U A B := by
  classical
  obtain ⟨i,tr,ri,p,free⟩ := e
  let A := fun v => decide ((v,true) ∈ tr)
  have agree : Agree S A tr := by
    intro v b hb sv
    cases b
    · exact decide_eq_false (fun ht => free v sv ⟨hb,ht⟩)
    · exact decide_eq_true hb
  let U := fun j => ∃ t, Path G j t ∧ Agree S A t
  let B := fun j => decide (Next G S A U j true)
  refine ⟨U,A,B,⟨i,ri,tr,p,agree⟩,?_⟩
  rintro j ⟨t,pt,at'⟩
  cases pt with
  | stop hp => exact Or.inl hp
  | @step j l v b t q edge tail =>
    right
    have nx : Next G S A U j b :=
      ⟨v,l,q,edge,⟨t,tail,fun w d hw => at' w d (List.mem_cons_of_mem _ hw)⟩,
        at' v b (by simp)⟩
    by_cases pos : Next G S A U j true
    · simp [B, pos]
    · cases b
      · simpa [B, pos] using nx
      · exact (pos nx).elim

end DAGBits

namespace DAGBits

theorem skip_spec (n : Nat) (w : Word) : skip n w = (w.drop n,n+1) := by
  induction n generalizing w with
  | zero => simp [skip]
  | succ n ih => cases w <;> simp [skip, ih]

theorem rows_spec (n k : Nat) (w : Word) : rows n k w = (w.drop (n*k),k*(n+2)+1) := by
  induction k generalizing w with
  | zero => simp [rows]
  | succ k ih => simp only [rows, skip_spec, ih, List.drop_drop]; congr 2 <;> ring

theorem push_spec (n i : Nat) : push n i = (n+i,n+1) := by
  induction n generalizing i with
  | zero => simp [push]
  | succ n ih => simp only [push,ih]; congr 1; omega

theorem offset_spec (n k i : Nat) : offset n k i = (k*n+i,k*(n+2)+1) := by
  induction k generalizing i with
  | zero => simp [offset]
  | succ k ih => simp only [offset,push_spec,ih]; congr 1 <;> ring

theorem seek_spec (w : Word) (n k i j : Nat) :
    seek w n k i j = (w.drop (n*(k*n+i)+j), k*(n+2)+1+(k*n+i)*(n+2)+1+(j+1)+1) := by
  simp only [seek,offset_spec,rows_spec,skip_spec,List.drop_drop]; congr 1

theorem seek_bound {n k i j : Nat} (w : Word) (hk : k ≤ 6) (hi : i ≤ n) (hj : j ≤ n) :
    (seek w n k i j).2 ≤ 32*(n+1)^2 := by
  rw [seek_spec]; dsimp
  have a := Nat.mul_le_mul_right (n+2) hk
  have b := Nat.mul_le_mul_right (n+2) (Nat.add_le_add (Nat.mul_le_mul_right n hk) hi)
  nlinarith

theorem lt_spec (a b : Nat) : (ltScan a b).1 = decide (a < b) ∧ (ltScan a b).2 ≤ a+1 := by
  induction a generalizing b with
  | zero => cases b <;> simp [ltScan]
  | succ a ih => cases b with
    | zero => simp [ltScan]
    | succ b => simp [ltScan, (ih b).1, (ih b).2]

theorem loop_spec (f : Nat → Timed Bool) (m : Nat) :
    (loop f m).1 = true ↔ ∀ i : Fin m, (f i).1 = true := by
  induction m with
  | zero => simp [loop]
  | succ m ih =>
    simp only [loop,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨last,rest⟩ i
      by_cases h : i.val = m
      · rw [h]; exact last
      · exact rest ⟨i,by omega⟩
    · exact fun h => ⟨h ⟨m,by omega⟩,fun i => h ⟨i,by omega⟩⟩

theorem loop_bound (f : Nat → Timed Bool) (m c : Nat) (h : ∀ i < m, (f i).2 ≤ c) :
    (loop f m).2 ≤ m*(c+2)+1 := by
  induction m with
  | zero => simp [loop]
  | succ m ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h m (by omega)
    simp only [loop,Nat.succ_mul]; omega

theorem run_iff (s : State) (p : Code) (e : Env) : (run s p e).1 = true ↔ Holds s p e := by
  induction p generalizing e with
  | bit => simp [run,seek_spec,List.head?_drop,Holds,cell]
  | lt => simp [run,Holds,(lt_spec ..).1]
  | neg _ ih => simp [run,Holds,← ih]
  | both _ _ ih jh => simp [run,Holds,ih,jh]
  | all _ _ ih => simp only [run,Holds,loop_spec,ih]

theorem run_bound (s : State) (p : Code) (e : Env) (h : ∀ r, e r ≤ s.size) :
    (run s p e).2 ≤ weight p * (s.size+1)^depth p := by
  have positive (d : Nat) : 0 < (s.size+1)^d := Nat.pow_pos (by omega)
  induction p generalizing e with
  | bit t k i j =>
    have := seek_bound (s.tape t) (show k.val ≤ 6 by omega) (h i) (h j)
    simp only [run,weight,depth]
    have := positive 2
    omega
  | lt i j => simp only [run,weight,depth]; nlinarith [(lt_spec (e i) (e j)).2,h i]
  | neg p ih =>
    simp only [run,weight,depth,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (ih e h) (positive _)
  | both p q ih jh =>
    have a := (ih e h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (Nat.le_max_left (depth p) (depth q))))
    have b := (jh e h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
      (Nat.le_max_right (depth p) (depth q))))
    simp only [run,weight,depth,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add a b) (positive _)
  | all r p ih =>
    simp only [run,weight,depth]
    refine (loop_bound _ _ (weight p * (s.size+1)^depth p) ?_).trans ?_
    · intro i hi
      apply ih
      intro a
      unfold put
      split <;> [omega; exact h a]
    · rw [Nat.pow_succ]
      have a := Nat.mul_le_mul_left s.size (positive (depth p))
      nlinarith [positive (depth p)]

end DAGBits

namespace DAGBits
open Reg Code

theorem hEither (s : State) (p q : Code) (e : Env) :
    Holds s (either p q) e ↔ Holds s p e ∨ Holds s q e := by
  simp only [either,Holds,not_and_or,not_not]
theorem hImplies (s : State) (p q : Code) (e : Env) :
    Holds s (implies p q) e ↔ (Holds s p e → Holds s q e) := by simp [implies,Holds]
theorem hIff (s : State) (p q : Code) (e : Env) :
    Holds s (iffC p q) e ↔ (Holds s p e ↔ Holds s q e) := by
  simp only [iffC,Holds,hImplies,iff_iff_implies_and_implies]
theorem hSome (s : State) (r : Reg) (p : Code) (e : Env) :
    Holds s (someC r p) e ↔ ∃ i : Fin s.size, Holds s p (put e r i) := by
  simp only [someC,Holds,not_forall_not]
theorem hEqual (s : State) (r u : Reg) (e : Env) :
    Holds s (equal r u) e ↔ e r = e u := by simp only [equal,Holds]; omega

theorem valid_iff (s : State) (e : Env) : Holds s validCode e ↔ Valid s.dag := by
  simp [validCode,pin,side,singleRow,existsRow,flag,hSome,hIff,hImplies,hEqual,Holds,
    State.tape,put,Valid,Single,GoodSide,State.dag,Fin.val_inj,and_assoc]

theorem hTest (s : State) (k : Fin 6) (r : Reg) (b : Bool) (e : Env) :
    Holds s (testBit k r b) e ↔ cell s.path s.size k (e r) (e r) = b := by
  cases b <;> simp [testBit,Holds,State.tape]

theorem hAdvance (s : State) (e : Env) (i : Fin s.size) (b : Bool) :
    Holds s (advance b) (put e src i) ↔ Next s.dag s.selected s.assign s.active i b := by
  cases b <;> simp [advance,activeAt,chose,flag,hSome,hImplies,hEqual,hTest,Holds,State.tape,
    put,Next,State.dag,State.selected,State.label,State.assign,State.active,Pick,Fin.val_inj]

theorem hFollow (s : State) (e : Env) (i : Fin s.size) :
    Holds s follow (put e src i) ↔ Next s.dag s.selected s.assign s.active i (s.branch i) := by
  simp only [follow,hEither,Holds,hTest,hAdvance]
  change (s.branch i = false ∧ _ ∨ s.branch i = true ∧ _) ↔ _
  cases s.branch i <;> simp

theorem path_iff (s : State) (e : Env) : Holds s pathCode e ↔
    Certificate s.dag s.selected s.active s.assign s.branch := by
  simp only [pathCode,Holds,hSome,hImplies,hEither,hFollow,flag,activeAt]
  rfl

theorem code_sizes : weight validCode = 1362 ∧ depth validCode = 5 ∧
    weight pathCode = 881 ∧ depth pathCode = 7 := by decide
end DAGBits

namespace DAGBits

@[simp] theorem pack_length (n k : Nat) (f) : (pack n k f).length = n*(k*n) := by simp [pack]

theorem unpack {n k p : Nat} (f : Nat → Fin n → Fin n → Bool) (hp : p < k) (i j : Fin n) :
    cell (pack n k f) n p i j = f p i j := by
  have np : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hi : p*n+i.val < k*n := by
    have := Nat.mul_le_mul_right n (show p+1 ≤ k from hp)
    rw [Nat.succ_mul] at this; omega
  have bound : n*(p*n+i.val)+j.val < n*(k*n) := by
    have := Nat.mul_le_mul_left n (show p*n+i.val+1 ≤ k*n from hi)
    rw [Nat.mul_succ] at this; omega
  have div : (n*(p*n+i.val)+j.val)/n = n*p+i.val := by
    rw [Nat.mul_add_div np,Nat.div_eq_of_lt j.isLt,Nat.add_zero,Nat.mul_comm p n]
  simp only [cell,pack,List.getElem?_ofFn,dif_pos bound,div,Nat.mul_add_mod,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Nat.mul_add_div np,
    Nat.div_eq_of_lt i.isLt,Nat.add_zero,dif_pos i.isLt,dif_pos j.isLt,Option.getD_some]

theorem header_spec (w : Word) :
    size w + (rest w).length = w.length ∧ (header w).2 = 2*size w+1 ∧
    w = List.replicate (size w) true ++ rest w ∧ (rest w = [] ∨ (rest w).head? = some false) := by
  induction w with
  | nil => simp [size,rest,header]
  | cons b w ih =>
    cases b
    · simp [size,rest,header]
    · obtain ⟨len,tick,eq,tail⟩ := ih
      change size w + 1 + (rest w).length = w.length+1 ∧ (header w).2+2 = 2*(size w+1)+1 ∧
        true::w = List.replicate (size w+1) true ++ rest w ∧ _
      exact ⟨by omega,by omega,by rw [List.replicate_succ,List.cons_append,← eq],tail⟩

theorem frame_iff (w : Word) : (endTest (size w) (rest w)).1 = true ↔ frame w := by
  have len := (header_spec w).1
  simp only [endTest,seek_spec,Nat.add_zero,frame]
  generalize eq : (rest w).drop (size w*(6*size w)) = u
  have le := List.length_drop (l := rest w) (i := size w*(6*size w))
  rw [eq] at le
  cases u with
  | nil => simp only [List.length_nil] at le; simp; omega
  | cons b u => cases u <;> simp only [List.length_cons,List.length_nil] at le <;> simp <;> omega

theorem parse (n : Nat) (body : Word) :
    (header (List.replicate n true ++ false :: body)).1 = (n,false::body) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.cons_append,header,ih]

theorem encode_spec (n : Nat) (f : Nat → Fin n → Fin n → Bool) :
    frame (encode n f) ∧ size (encode n f) = n ∧ (rest (encode n f)).tail = pack n 6 f := by
  simp [frame,encode,size,rest,parse,Nat.add_assoc,Nat.add_comm]

theorem witnesses {n : Nat} (M : Fin n → Fin n → Prop) :
    ∃ m : Word, m.length = n*(1*n) ∧
      ∀ i j : Fin n, cell m n 0 i j = true ↔ M i j := by
  classical
  let f := fun (_ : Nat) i j => decide (M i j)
  exact ⟨pack n 1 f,pack_length ..,fun i j => by rw [unpack f (by decide : 0 < 1)]; simp [f]⟩

theorem paths {n : Nat} (U : Fin n → Prop) (A B : Fin n → Bool) :
    ∃ p : Word, p.length = n*(3*n) ∧ (∀ i : Fin n, cell p n 0 i i = true ↔ U i) ∧
      (∀ i : Fin n, cell p n 1 i i = A i) ∧ ∀ i : Fin n, cell p n 2 i i = B i := by
  classical
  let f := fun (t : Nat) i (_ : Fin n) => if t = 0 then decide (U i) else if t = 1 then A i else B i
  refine ⟨pack n 3 f,pack_length ..,?_,?_,?_⟩
  · intro i; rw [unpack f (by decide : 0 < 3)]; simp [f]
  · intro i; rw [unpack f (by decide : 1 < 3)]; rfl
  · intro i; rw [unpack f (by decide : 2 < 3)]; rfl

end DAGBits

namespace DAGBits

theorem validRun (w m p : Word) :
    (run (input w m p) validCode (fun _ => 0)).1 = true ↔ Valid (decoded w) :=
  (run_iff ..).trans (valid_iff ..)
theorem pathRun (w m p : Word) :
    (run (input w m p) pathCode (fun _ => 0)).1 = true ↔ evidence w m p :=
  (run_iff ..).trans (path_iff ..)

theorem judge_spec (w m p : Word) :
    ((judge w m p).1 = none ↔ ¬legal w) ∧
    ((judge w m p).1 = some true ↔ legal w ∧ evidence w m p) ∧
    ((judge w m p).1 = some false ↔ legal w ∧ ¬evidence w m p) := by
  have raw : (judge w m p).1 =
      if (endTest (size w) (rest w)).1 then
        if (run (input w m p) validCode (fun _ => 0)).1 then
          some (run (input w m p) pathCode (fun _ => 0)).1
        else none
      else none := by
    dsimp only [judge,input,size,rest]
    split_ifs <;> simp_all
  rw [raw]
  unfold legal
  rw [← frame_iff w, ← validRun w m p, ← pathRun w m p]
  split_ifs <;> simp_all

theorem time_bound (w m p : Word) : (judge w m p).2 ≤ 2300*(w.length+1)^7 := by
  let s := input w m p
  have hs : s.size = size w := rfl
  have hv := run_bound s validCode (fun _ => 0) (fun _ => Nat.zero_le _)
  have hp := run_bound s pathCode (fun _ => 0) (fun _ => Nat.zero_le _)
  obtain ⟨a,b,c,d⟩ := code_sizes
  rw [a,b,hs] at hv
  rw [c,d,hs] at hp
  have ht : (endTest (size w) (rest w)).2 ≤ 32*(size w+1)^2 + 2 :=
    Nat.add_le_add_right (seek_bound _ (by decide : 6 ≤ 6) (Nat.zero_le _) (Nat.zero_le _)) 2
  obtain ⟨len,tick,_⟩ := header_spec w
  have pos : 0 < size w + 1 := by omega
  have a1 := Nat.pow_le_pow_right pos (by decide : 1 ≤ 7)
  rw [pow_one] at a1
  have a2 := Nat.pow_le_pow_right pos (by decide : 2 ≤ 7)
  have a5 := Nat.pow_le_pow_right pos (by decide : 5 ≤ 7)
  have large := Nat.pow_le_pow_left (show size w + 1 ≤ w.length + 1 by omega) 7
  dsimp only [judge]
  dsimp only [s,input,size,rest] at *
  split_ifs <;> dsimp only <;> omega

theorem witness_size (w : Word) (h : frame w) :
    size w*(1*size w) ≤ w.length ∧ size w*(3*size w) ≤ w.length := by
  unfold frame at h
  constructor <;> nlinarith

theorem labels_complete (w : Word) (h : frame w) (S : Finset (Fin (size w)))
    (hs : S.card ≤ (slots (decoded w)).card) :
    ∃ m : Word, m.length ≤ w.length ∧ labels w m = S := by
  obtain ⟨M,eq⟩ := encodeSet (decoded w) S hs
  obtain ⟨m,l,me⟩ := witnesses M
  have em : (input w m []).label = M := funext fun i => funext fun j => propext (me i j)
  refine ⟨m,l.le.trans (witness_size w h).1,?_⟩
  unfold labels State.selected
  rw [em]
  exact eq

theorem evidence_complete (w m : Word) (h : frame w) (e : Escapes (decoded w) (labels w m)) :
    ∃ p : Word, p.length ≤ w.length ∧ evidence w m p := by
  obtain ⟨U,A,B,c⟩ := complete e
  obtain ⟨p,l,u,a,b⟩ := paths U A B
  have hu : (input w m p).active = U := funext fun i => propext (u i)
  have ha : (input w m p).assign = A := funext a
  have hb : (input w m p).branch = B := funext b
  refine ⟨p,l.le.trans (witness_size w h).2,?_⟩
  unfold evidence
  rw [hu,ha,hb]
  exact c

theorem path_certificate (w m : Word) :
    (legal w ∧ Escapes (decoded w) (labels w m)) ↔
      ∃ p : Word, p.length ≤ w.length ∧ (judge w m p).1 = some true := by
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨p,l,c⟩ := evidence_complete w m h.1 e
    exact ⟨p,l,(judge_spec ..).2.1.mpr ⟨h,c⟩⟩
  · rintro ⟨p,_,j⟩
    obtain ⟨h,c⟩ := (judge_spec ..).2.1.mp j
    exact ⟨h,sound h.2 c⟩

theorem two_blocks (w : Word) : language w ↔
    ∃ m : Word, m.length ≤ w.length ∧ ∀ p : Word, p.length ≤ w.length →
      (judge w m p).1 = some false := by
  constructor
  · rintro ⟨h,S,hs,block⟩
    obtain ⟨m,l,eq⟩ := labels_complete w h.1 S hs
    refine ⟨m,l,fun p _ => (judge_spec ..).2.2.mpr ⟨h,?_⟩⟩
    intro ev
    apply block
    rw [← eq]
    exact sound h.2 ev
  · rintro ⟨m,_,safe⟩
    have h := ((judge_spec ..).2.2.mp (safe [] (Nat.zero_le _))).1
    refine ⟨h,labels w m,budget _ _,?_⟩
    intro e
    obtain ⟨p,l,c⟩ := evidence_complete w m h.1 e
    exact ((judge_spec ..).2.2.mp (safe p l)).2 c

end DAGBits

namespace DAGBits

variable {n : Nat}

theorem roundtrip (G : Graph n) : bodyDag n (pack n 6 (fields G)) = G := by
  classical
  have rt : ∀ i : Fin n, cell (pack n 6 (fields G)) n 0 i i = true ↔ G.root i := by
    intro i; rw [unpack _ (by decide : 0 < 6)]; simp [fields]
  have ps : ∀ i : Fin n, cell (pack n 6 (fields G)) n 1 i i = true ↔ G.poison i := by
    intro i; rw [unpack _ (by decide : 1 < 6)]; simp [fields]
  have sl : ∀ i : Fin n, cell (pack n 6 (fields G)) n 2 i i = true ↔ G.slot i := by
    intro i; rw [unpack _ (by decide : 2 < 6)]; simp [fields]
  have qu : ∀ i j : Fin n, cell (pack n 6 (fields G)) n 3 i j = true ↔ G.query i j := by
    intro i j; rw [unpack _ (by decide : 3 < 6)]; simp [fields]
  have ed : ∀ b : Bool, ∀ i j : Fin n,
      cell (pack n 6 (fields G)) n (if b then 5 else 4) i j = true ↔ G.edge b i j := by
    intro b i j; cases b <;> rw [unpack _ (by decide)] <;> simp [fields]
  change Graph.mk _ _ _ _ _ = G
  conv_rhs => change Graph.mk G.root G.poison G.slot G.query G.edge
  rw [Graph.mk.injEq]
  exact ⟨funext fun i => propext (rt i),funext fun i => propext (ps i),
    funext fun i => propext (sl i),funext fun i => funext fun j => propext (qu i j),
    funext fun b => funext fun i => funext fun j => propext (ed b i j)⟩

theorem graph_language (G : Graph n) : language (encode n (fields G)) ↔ Valid G ∧ Blocked G := by
  obtain ⟨f,sz,body⟩ := encode_spec n (fields G)
  let w := encode n (fields G)
  change (frame w ∧ Valid (bodyDag (size w) (rest w).tail)) ∧ Blocked (bodyDag (size w) (rest w).tail) ↔ _
  rw [show size w = n from sz,show (rest w).tail = pack n 6 (fields G) from body,roundtrip]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨f,h.1⟩,h.2⟩⟩

/-- Upper bound for this explicit unary-counter, sequential bit-stack verifier.
    This is not a theorem about the number of execution steps of Lean or TM2. -/
theorem result (w : Word) : WordContract w :=
  ⟨time_bound w,fun m p => (judge_spec w m p).1,path_certificate w,two_blocks w⟩

theorem input_roundtrip : EncodingContract := by
  intro d G
  obtain ⟨fr,sz,tail⟩ := encode_spec d (fields G)
  refine ⟨?_,sz,?_,graph_language G⟩
  · unfold frame at fr
    rw [sz] at fr
    exact fr
  · rw [tail]
    exact roundtrip G

end DAGBits

open DAGBits

theorem solution : DAGBits.Statement :=
  ⟨input_roundtrip, fun _ _ h _ _ p => length_bound h p,
    fun w => ⟨result w, fun m => budget (decoded w) (input w m []).label,
      labels_complete w, fun m p => (judge_spec w m p).2.2⟩⟩
