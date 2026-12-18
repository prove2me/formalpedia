-- Prove2me | solution 1 for DynApproxIdx.Main.native_persistent_search
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:42:06.521949+00:00
-- url     : https://prove2.me/submissions/fc0db456-7444-45b4-a12b-34773fb8183f

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativePersistentLCE
open DynApproxIdx.Main.NativeFragmentSplit (assigns)
open DynApproxIdx.Main.NativeLiteralSliceEqual (Directory Terminal RowSource Round Cursor)
open DynApproxIdx.Main.NativeFragmentEndpoint (Frontier words)
open DynApproxIdx.Main.NativeContextRead (treeAt word)
open DynApproxIdx.Main.ErrataDivergence (lcp)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureArena (Bin)

set_option maxRecDepth 4096

private def Frame (q : ℕ) (s t : NatState) :=
  t.input=s.input ∧ t.output=s.output ∧
    ∀ j, j ∉ scratch → (j<q+10 ∨ q+19≤j) → t.mem j=s.mem j

private theorem Frame.trans {q : ℕ} {s t u : NatState} (h : Frame q s t) (g : Frame q t u) :
    Frame q s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,fun j a b => (g.2.2 j a b).trans (h.2.2 j a b)⟩

private theorem Frame.heap {q : ℕ} {s t : NatState} (h : Frame q s t) {i : ℕ}
    (a : 128 ≤ i) (b : i < q) : t.mem i = s.mem i := by
  apply h.2.2 i _ (.inl (by omega))
  simp [scratch, NativeLiteralSliceEqual.scratch, NativeLiteralSliceEqual.rowCells,
    NativeFragmentSplit.scratch, NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
  omega

private theorem tree_frame {R C q : ℕ} {s t : NatState} {f : Bin → NativeParseInfo.Summary}
    {p : ℕ} {a : Bin} (frame : Frame q s t) (old : treeAt R C q f s.mem p a) :
    treeAt R C q f t.mem p a := by
  induction a generalizing p with
  | tip =>
    rw [treeAt] at old ⊢
    obtain ⟨lo,hi,blo,bhi,st,rest⟩ := old
    refine ⟨lo,hi,blo,bhi,?_,rest⟩
    intro i bound
    have le : i < 9 := bound
    rw [frame.heap (by omega) (by omega)]
    exact st i bound
  | fork _ a b l r =>
    rw [treeAt] at old ⊢
    obtain ⟨lo,hi,blo,bhi,st,ct,sz,al,ar⟩ := old
    refine ⟨lo,hi,blo,bhi,?_,ct,sz,?_,?_⟩
    · intro i bound
      have le : i < 9 := bound
      rw [frame.heap (by omega) (by omega)]
      exact st i bound
    · rw [frame.heap (by omega) (by omega)]
      exact l al
    · rw [frame.heap (by omega) (by omega)]
      exact r ar

private theorem row_frame {R q d : ℕ} {s t : NatState} {name inv op xs a}
    (frame : Frame q s t) (old : RowSource R q d name inv op xs a s.mem) :
    RowSource R q d name inv op xs a t.mem := by
  refine ⟨old.low,old.endRow,?_,old.rootFit,old.planeFit,old.population,old.mode,
    old.content,?_,old.names⟩
  · intro i
    have lo := old.low
    have hi := old.endRow
    simp only [FixedScaleController.rowAddress,Nat.mul_zero,Nat.add_zero]
    rw [frame.heap (by omega) (by omega)]
    exact old.entry i
  · have tr := old.tree
    cases e : a.tree with
    | none => trivial
    | some u =>
      rw [e] at tr
      exact ⟨tree_frame frame tr.1,tr.2⟩

private theorem terminal_frame {R q tag : ℕ} {s t : NatState} {name inv xs}
    (frame : Frame q s t) (old : Terminal R q tag name inv xs s.mem) :
    Terminal R q tag name inv xs t.mem :=
  ⟨old.low,old.high,old.single,(frame.heap old.low old.high).trans old.stored,old.names⟩

private theorem directory_frame {R q ta tb da db : ℕ} {s t : NatState} {name inv xs ys rs}
    (frame : Frame q s t) (old : Directory R q ta tb name inv s.mem da db xs ys rs) :
    Directory R q ta tb name inv t.mem da db xs ys rs := by
  induction rs generalizing da db xs ys with
  | nil => exact ⟨terminal_frame frame old.1,terminal_frame frame old.2⟩
  | cons _ _ ih => exact ⟨row_frame frame old.1,row_frame frame old.2.1,ih old.2.2⟩

private theorem Frame.put {q : ℕ} {s : NatState} {i : ℕ} (v : ℕ) (hi : i ∈ scratch) :
    Frame q s (s.put i v) := by
  refine ⟨rfl,rfl,?_⟩
  intro j hj _
  exact Function.update_of_ne (show j ≠ i from fun h => hj (h.symm ▸ hi)) _ _

private theorem Frame.inputs {q da db ta tb n l r N : ℕ} {s t : NatState} (fr : Frame q s t)
    (hq : 128 ≤ q) (h : Inputs s da db q ta tb n l r N) : Inputs t da db q ta tb n l r N := by
  have ok (i : ℕ) (hi : (16 ≤ i ∧ i ≤ 21) ∨ i = 37 ∨ i = 42 ∨ i = 59) : t.mem i = s.mem i := by
    apply fr.2.2 i _ (.inl (by omega))
    simp [scratch, NativeLiteralSliceEqual.scratch, NativeLiteralSliceEqual.rowCells,
      NativeFragmentSplit.scratch, NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
    omega
  constructor
  · exact (ok 16 (by omega)).trans h.first
  · exact (ok 17 (by omega)).trans h.second
  · exact (ok 18 (by omega)).trans h.depth
  · exact (ok 37 (by omega)).trans h.temp
  · exact (ok 42 (by omega)).trans h.topA
  · exact (ok 59 (by omega)).trans h.topB
  · exact (ok 19 (by omega)).trans h.left
  · exact (ok 20 (by omega)).trans h.right
  · exact (ok 21 (by omega)).trans h.limit

private theorem row_fit {R q d : ℕ} {s : NatState} {name inv op xs a}
    (old : RowSource R q d name inv op xs a s.mem) (hr : 2 < R) : xs.length < R := by
  have tr := old.tree
  have words' := old.content
  cases e : a.tree with
  | none =>
    rw [e] at words'
    rw [← words']
    exact Nat.lt_trans (show 0 < 2 by decide) hr
  | some u =>
    rw [e] at words' tr
    rw [← words']
    exact tr.2.count

private theorem fits {R q da db ta tb : ℕ} {s : NatState} {name inv a b rs}
    (old : Directory R q ta tb name inv s.mem da db a b rs) (hr : 2 < R) :
    a.length < R ∧ b.length < R := by
  cases rs with
  | nil =>
    have := old.1.single
    have := old.2.single
    omega
  | cons _ _ => exact ⟨row_fit old.1 hr, row_fit old.2.1 hr⟩

private theorem div2 (a : Expr) : a / 2 = Expr.bin .div a (.lit 2) := rfl
private theorem subOne (a b : Expr) : a - b = Expr.bin .sub a b := rfl
private theorem natDiv (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem natSub (a b : ℕ) : Nat.sub a b = a - b := rfl

set_option maxHeartbeats 1500000

private theorem stage_exec {q R da db ta tb n l r N : ℕ} {s : NatState}
    (hq : 128 ≤ q) (hr : q+19 < R) (ha : da<R) (hb : db<R) (hd : n<R)
    (hN : N<R) (hl : l<R) (hu : r<R) (h : Inputs s da db q ta tb n l r N)
    (bound : s.mem 22 + s.mem 23 ≤ N) (pos : 0 < s.mem 23) :
    ∃ t, BEval R stage s 9 t ∧ Frame q s t ∧
      Cursor t da db q ta tb n l (l+(s.mem 22+s.mem 23/2+1)) r (r+(s.mem 22+s.mem 23/2+1)) ∧
      t.mem 4 = s.mem 23/2 ∧ t.mem 5 = s.mem 22+s.mem 23/2+1 ∧
      t.mem 22 = s.mem 22 ∧ t.mem 23 = s.mem 23 := by
  unfold stage
  simp only [assigns]
  refine ⟨_, Executes.seq (m:=1) (n:=8) (.set ?_)
    (.seq (m:=1) (n:=7) (.set ?_)
    (.seq (m:=1) (n:=6) (.set ?_)
    (.seq (m:=1) (n:=5) (.set ?_)
    (.seq (m:=1) (n:=4) (.set ?_)
    (.seq (m:=1) (n:=3) (.set ?_)
    (.seq (m:=1) (n:=2) (.set ?_)
    (.seq (m:=1) (n:=1) (.set ?_)
    (.seq (.set ?_) (.skip _))))))))), ?_, ?_, ?_⟩
  case refine_10 =>
    repeat' first | exact Frame.put _ (by simp [scratch, NativeLiteralSliceEqual.scratch])
                  | refine Frame.trans ?_ (Frame.put _ (by simp [scratch, NativeLiteralSliceEqual.scratch]))
  case refine_11 => constructor <;> simp [natDiv,natSub,div2,NatState.put,Expr.eval,Op.nat,h.first,h.second,h.depth,h.temp,h.topA,h.topB,h.left,h.right]
  all_goals simp [natDiv,natSub,div2,subOne,Expr.small,Expr.eval,NatState.put,Outside,Op.nat,h.first,h.second,h.depth,h.temp,h.topA,h.topB,h.left,h.right] <;> omega
private theorem prefix_test (xs ys : List ℕ) (n : ℕ) (h : n ≤ xs.length) (g : n ≤ ys.length) :
    xs.take n = ys.take n ↔ n ≤ lcp xs ys := by
  induction n generalizing xs ys with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases ys with
      | nil => simp at g
      | cons y ys =>
        simp only [List.length_cons] at h g
        by_cases e : x=y
        · subst y
          simp [lcp,Nat.add_comm 1,ih xs ys (by omega) (by omega)]
        · simp [lcp,e]

private theorem lcp_le (xs ys : List ℕ) : lcp xs ys ≤ xs.length ∧ lcp xs ys ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp [lcp]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lcp]
    | cons y ys =>
      have := ih ys
      simp only [lcp,List.length_cons]
      split <;> omega

private theorem advance_exec {q R N lo width wanted : ℕ} {s : NatState}
    (hN : N<R) (lower : lo ≤ wanted) (upper : wanted ≤ lo + width)
    (legal : lo + width ≤ N) (pos : 0 < width)
    (v4 : s.mem 4 = width/2) (v5 : s.mem 5 = lo+width/2+1)
    (v22 : s.mem 22 = lo) (v23 : s.mem 23 = width)
    (v30 : s.mem 30 = if lo+width/2+1 ≤ wanted then 1 else 0) :
    ∃ i t, i ≤ 3 ∧ BEval R afterProbe s i t ∧ Frame q s t ∧
      t.mem 22 ≤ wanted ∧ wanted ≤ t.mem 22+t.mem 23 ∧
      t.mem 22 + t.mem 23 ≤ N ∧ t.mem 23 ≤ width/2 := by
  unfold afterProbe
  by_cases good : lo+width/2+1 ≤ wanted
  · rw [if_pos good] at v30
    simp only [assigns]
    refine ⟨3,_,by decide,Executes.yes (n:=2) ?_ ?_
      (.seq (.set ?_) (.seq (.set ?_) (.skip _))),?_,?_⟩
    case refine_5 => refine Frame.trans ?_ (Frame.put _ (by simp [scratch])); exact Frame.put _ (by simp [scratch])
    all_goals simp [natDiv,natSub,div2,subOne,Expr.small,Expr.eval,NatState.put,Outside,Op.nat,v4,v5,v22,v23,v30] <;> omega
  · rw [if_neg good] at v30
    refine ⟨2,_,by decide,Executes.no ?_ ?_ (.set ?_),Frame.put _ (by simp [scratch]),?_⟩
    all_goals simp [natDiv,natSub,div2,subOne,Expr.small,Expr.eval,NatState.put,Outside,Op.nat,v4,v5,v22,v23,v30] <;> omega
private theorem step_exec (literal : NativeLiteralSliceEqual.Natural)
    {R q da db ta tb l r N : ℕ} {name inv} {a b : List ℕ} {rs : List Round} {s : NatState}
    (hq : 128 ≤ q) (hr : q+19 < R) (ha : da<R) (hb : db<R) (hd : rs.length<R)
    (hN : N<R) (hl : l+N≤a.length) (hu : r+N≤b.length)
    (dir : Directory R q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs)
    (h : Inputs s da db q ta tb rs.length l r N)
    (lower : s.mem 22 ≤ min N (lcp (a.drop l) (b.drop r)))
    (upper : min N (lcp (a.drop l) (b.drop r)) ≤ s.mem 22 + s.mem 23)
    (bound : s.mem 22 + s.mem 23 ≤ N) (pos : 0 < s.mem 23) :
    ∃ i t, i ≤ NativeLiteralSliceEqual.work rs + 12 ∧ BEval R step s i t ∧ Frame q s t ∧
      t.mem 22 ≤ min N (lcp (a.drop l) (b.drop r)) ∧
      min N (lcp (a.drop l) (b.drop r)) ≤ t.mem 22+t.mem 23 ∧
      t.mem 22 + t.mem 23 ≤ N ∧ t.mem 23 ≤ s.mem 23 / 2 := by
  have fit := fits dir (by omega)
  simp only [List.length_map] at fit
  obtain ⟨v, ev, fv, cursor, r4, r5, r22, r23⟩ :=
    stage_exec hq hr ha hb hd hN (by omega) (by omega) h bound pos
  let k := s.mem 22 + s.mem 23/2 + 1
  obtain ⟨i, u, ci, ce, bit, cin, cout, keep⟩ := literal.1 R q da db ta tb l (l+k) r (r+k) name inv a b rs v
    hq hr hd (by omega) (by unfold k; omega) (by omega) (by unfold k; omega)
    (directory_frame fv dir) cursor
  have fu : Frame q v u := by
    refine ⟨cin,cout,?_⟩
    intro j hj hx
    exact keep j (fun hj' => hj (Finset.mem_union_left _ hj')) hx
  have f (j : ℕ) (hj : j=4 ∨ j=5 ∨ j=22 ∨ j=23) : u.mem j = v.mem j := by
    apply keep j _ (.inl (by omega))
    simp [NativeLiteralSliceEqual.scratch, NativeLiteralSliceEqual.rowCells,
      NativeFragmentSplit.scratch, NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
    omega
  have kl : k ≤ (a.drop l).length := by rw [List.length_drop]; unfold k; omega
  have kr : k ≤ (b.drop r).length := by rw [List.length_drop]; unfold k; omega
  have test : k ≤ lcp (a.drop l) (b.drop r) ↔ k ≤ min N (lcp (a.drop l) (b.drop r)) := by
    unfold k
    omega
  simp only [Nat.add_sub_cancel_left,prefix_test _ _ k kl kr,test] at bit
  obtain ⟨j,t,cj,ej,fj,rest⟩ := advance_exec (q:=q) hN lower upper bound pos
    ((f 4 (by omega)).trans r4) ((f 5 (by omega)).trans r5)
    ((f 22 (by omega)).trans r22) ((f 23 (by omega)).trans r23) bit
  exact ⟨9+(i+j), t, by omega, Executes.seq ev (.seq ce ej),fv.trans (fu.trans fj),rest⟩
private theorem loop_exec (literal : NativeLiteralSliceEqual.Natural)
    {R q da db ta tb l r N : ℕ} {name inv} {a b : List ℕ} {rs : List Round} {s : NatState}
    (hq : 128 ≤ q) (hr : q+19 < R) (ha : da<R) (hb : db<R) (hd : rs.length<R)
    (hN : N<R) (hl : l+N≤a.length) (hu : r+N≤b.length)
    (dir : Directory R q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs)
    (h : Inputs s da db q ta tb rs.length l r N)
    (lower : s.mem 22 ≤ min N (lcp (a.drop l) (b.drop r)))
    (upper : min N (lcp (a.drop l) (b.drop r)) ≤ s.mem 22 + s.mem 23)
    (bound : s.mem 22 + s.mem 23 ≤ N)
    (fuel : ℕ) (enough : s.mem 23 < 2^fuel) :
    ∃ i t, i ≤ (NativeLiteralSliceEqual.work rs + 14)*fuel + 1 ∧ BEval R loop s i t ∧ Frame q s t ∧
      t.mem 22 = min N (lcp (a.drop l) (b.drop r)) := by
  induction fuel generalizing s with
  | zero =>
    rw [pow_zero] at enough
    refine ⟨1,s, by simp, Executes.stop ?_ ?_,⟨rfl,rfl,fun _ _ _ => rfl⟩,by omega⟩
    all_goals simp [Expr.small, Outside, Expr.eval] <;> omega
  | succ fuel ih =>
    by_cases zero : s.mem 23 = 0
    · refine ⟨1,s, by omega, Executes.stop ?_ ?_,⟨rfl,rfl,fun _ _ _ => rfl⟩,by omega⟩
      all_goals simp [Expr.small, Outside, Expr.eval, zero] <;> omega
    obtain ⟨i,t,ci,ei,fr,low,up,bd,half⟩ := step_exec literal hq hr ha hb hd hN hl hu dir h lower upper bound (by omega)
    rw [pow_succ] at enough
    obtain ⟨j,u,cj,ej,fr',result⟩ := ih (directory_frame fr dir) (fr.inputs hq h) low up bd (by omega)
    refine ⟨1+i+j,u,?_,Executes.more ?_ ?_ ei ej,fr.trans fr',result⟩
    · rw [Nat.mul_succ]
      omega
    all_goals simp [Expr.small, Outside, Expr.eval] <;> omega

theorem solution : NativeLiteralSliceEqual.Natural → Natural := by
  intro literal
  constructor
  · intro R q da db ta tb l r N name inv a b rs s hq hr ha hb hd hN hl hu dir h
    let t := (s.put 22 0).put 23 N
    have frame : Frame q s t := by
      exact Frame.trans (Frame.put _ (by simp [scratch])) (Frame.put _ (by simp [scratch]))
    have eval : BEval R (assigns [(22,0),(23,reg 21)]) s 2 t := by
      have init := h.limit
      unfold t
      rw [← init]
      simp only [assigns]
      refine Executes.seq (.set ?_) (.seq (.set ?_) (.skip _))
      all_goals simp [Expr.small,Outside,NatState.put,init] <;> omega
    have x : t.mem 22 = 0 := by simp [t,NatState.put]
    have y : t.mem 23 = N := by simp [t,NatState.put]
    obtain ⟨i,z,ci,ei,fz,res⟩ := loop_exec literal hq hr ha hb hd hN hl hu (directory_frame frame dir)
      (frame.inputs hq h) (by omega) (by omega) (by omega) (Nat.clog 2 (N+1))
      (by have := Nat.le_pow_clog (show 1 < 2 by decide) (N+1); omega)
    exact ⟨2+i,z,by unfold work; omega,Executes.seq eval ei,res,frame.trans fz⟩
  · unfold program loop step afterProbe stage
    refine ⟨?_,?_,?_,literal.2,?_⟩ <;> try simp only [assigns,Cmd.room]
    all_goals decide
