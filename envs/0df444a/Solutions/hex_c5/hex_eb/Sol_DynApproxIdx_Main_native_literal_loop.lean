-- Prove2me | solution 1 for DynApproxIdx.Main.native_literal_loop
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T08:41:37.889649+00:00
-- url     : https://prove2.me/submissions/fe763eff-5088-4a52-9a20-c0cc12f51514

import Definitions.hex_e8.hex_fd.Def_DynApproxIdx_Main_NativeLiteralSliceEqual
open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeLiteralSliceEqual
open DynApproxIdx.Main.NativeFragmentSplit (assigns)
open DynApproxIdx.Main.NativeFragmentEndpoint (Frontier words nameWord depth)
open DynApproxIdx.Main.NativeContextRead (treeAt word)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.SignatureArena (Bin pointer cell)
open DynApproxIdx.Main.NativeParseInfo (kind)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private theorem initial (x : ParseSymbol) (xs : List ParseSymbol) :
    List.replicate (takeInitial x xs).1 x ++ (takeInitial x xs).2 = xs := by
  induction xs with
  | nil => simp [takeInitial]
  | cons y ys ih =>
    by_cases e : x=y
    · subst y
      simp [takeInitial,List.replicate_succ,ih]
    · simp [takeInitial,e]

private theorem end_cut (op : FragmentPass) (rev : Bool) (xs : List ParseSymbol) :
    rowTokens (clipFragmentEnd op rev xs).1 ++ (clipFragmentEnd op rev xs).2 = xs := by
  cases xs with
  | nil => simp [clipFragmentEnd,rowTokens]
  | cons x xs =>
    cases op with
    | runs => simp [clipFragmentEnd,rowTokens,List.replicate_succ,initial]
    | half L => cases rev <;> by_cases e : x ∈ L <;> simp [clipFragmentEnd,rowTokens,e]

private theorem decomp (op : FragmentPass) (xs : List ParseSymbol) :
    rowTokens (fragmentCut op xs).left ++ (fragmentCut op xs).middle ++ rowTokens (fragmentCut op xs).right = xs := by
  have a := end_cut op false xs
  have b := congrArg List.reverse (end_cut op true (clipFragmentEnd op false xs).2.reverse)
  have rv (r : Option FragmentRow) : (rowTokens r).reverse = rowTokens r := by
    cases r with
    | none => rfl
    | some p => simp [rowTokens]
  rw [List.reverse_append,rv,List.reverse_reverse] at b
  simp only [fragmentCut,List.append_assoc,b,a]

private theorem runs_spell (xs : List ParseSymbol) : fragmentSpelling (runLevel xs) = fragmentSpelling xs := by
  unfold runLevel fragmentSpelling
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parseRuns]
    cases e : parseRuns xs with
    | nil =>
      rw [e] at ih
      simp [← ih,ParseSymbol.spell]
    | cons z zs =>
      rcases z with ⟨y,n⟩
      rw [e] at ih
      by_cases he : x=y
      · subst y
        simp only [if_true,List.map_cons,List.flatMap_cons,ParseSymbol.spell,List.replicate_succ,
          List.flatten_cons,List.append_assoc] at ih ⊢
        rw [ih]
      · simp only [if_neg he,List.map_cons,List.flatMap_cons,ParseSymbol.spell,List.replicate_succ,
          List.flatten_cons,List.replicate_zero,List.flatten_nil,List.append_nil] at ih ⊢
        rw [ih]

private theorem half_spell (L : Finset ParseSymbol) (xs : List ParseSymbol) :
    fragmentSpelling (halfLevel L xs) = fragmentSpelling xs := by
  induction xs using halfLevel.induct L with
  | case1 => rfl
  | case2 => rfl
  | case3 x y xs h ih =>
    unfold fragmentSpelling at *
    rw [halfLevel,if_pos h]
    simp [ParseSymbol.spell,ih]
  | case4 x y xs h ih =>
    unfold fragmentSpelling at *
    rw [halfLevel,if_neg h,List.flatMap_cons,ih]
    rfl

private theorem spell (op : FragmentPass) (xs : List ParseSymbol) :
    fragmentSpelling (op.apply xs) = fragmentSpelling xs := by
  cases op with
  | runs => exact runs_spell xs
  | half L => exact half_spell L xs

private theorem token_same {R : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
    {x y : Option FragmentRow} (hx : Names R name inv (rowTokens x))
    (hy : Names R name inv (rowTokens y)) (eq : nameWord name x = nameWord name y) :
    rowTokens x = rowTokens y := by
  cases x with
  | none => cases y <;> simp_all [nameWord]
  | some x =>
    rcases x with ⟨u,n⟩
    cases y with
    | none => simp [nameWord] at eq
    | some y =>
      rcases y with ⟨v,m⟩
      simp [nameWord] at eq
      obtain ⟨e,rfl⟩ := eq
      cases n with
      | zero => simp [rowTokens]
      | succ n =>
        have hu := (hx u (by simp [rowTokens,List.replicate_succ])).2
        have hv := (hy v (by simp [rowTokens,List.replicate_succ])).2
        rw [e,hv] at hu
        rw [hu]

private theorem name_bounds {R : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
    (op : FragmentPass) {xs : List ParseSymbol} (n : Names R name inv xs) :
    Names R name inv (rowTokens (fragmentCut op xs).left) ∧
    Names R name inv (rowTokens (fragmentCut op xs).right) := by
  constructor
  · intro u hu
    apply n
    rw [← decomp op xs]
    exact List.mem_append_left _ (List.mem_append_left _ hu)
  · intro u hu
    apply n
    rw [← decomp op xs]
    exact List.mem_append_right _ hu

private theorem edge_fit {R : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
    (hr : 0 < R) (op : FragmentPass) {xs : List ParseSymbol} (n : Names R name inv xs)
    (h : xs.length < R) :
    let c := fragmentCut op xs
    (nameWord name c.left).1 < R ∧ (nameWord name c.left).2 < R ∧
    (nameWord name c.right).1 < R ∧ (nameWord name c.right).2 < R := by
  have any (row : Option FragmentRow) (names : Names R name inv (rowTokens row))
      (len : (rowTokens row).length < R) (ok : row = none ∨ ∃ x j, row = some (x,j+1)) :
      (nameWord name row).1 < R ∧ (nameWord name row).2 < R := by
    rcases ok with rfl | ⟨x,j,rfl⟩
    · exact ⟨hr,hr⟩
    · exact ⟨(names x (by simp [rowTokens,List.replicate_succ])).1,by simpa [rowTokens,nameWord] using len⟩
  have nonempty (rev : Bool) (s : List ParseSymbol) :
      (clipFragmentEnd op rev s).1 = none ∨ ∃ x j, (clipFragmentEnd op rev s).1 = some (x,j+1) := by
    cases s with
    | nil => exact Or.inl rfl
    | cons x xs =>
      cases op with
      | runs => exact Or.inr ⟨x,_,rfl⟩
      | half L =>
        cases rev <;> by_cases e : x ∈ L <;> simp [clipFragmentEnd,e]
  obtain ⟨l,r⟩ := name_bounds op n
  have eq := congrArg List.length (decomp op xs)
  simp only [List.length_append] at eq
  obtain ⟨ll,lr⟩ := any _ l (by omega) (nonempty false xs)
  exact ⟨ll,lr,any _ r (by omega) (nonempty true (clipFragmentEnd op false xs).2.reverse)⟩

private theorem propagate {R : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
    (op : FragmentPass) {xs ys : List ParseSymbol} (nx : Names R name inv xs) (ny : Names R name inv ys)
    (l : nameWord name (fragmentCut op xs).left = nameWord name (fragmentCut op ys).left)
    (r : nameWord name (fragmentCut op xs).right = nameWord name (fragmentCut op ys).right)
    (inside : fragmentSpelling (retainedFragment op xs) = fragmentSpelling (retainedFragment op ys)) :
    fragmentSpelling xs = fragmentSpelling ys := by
  unfold retainedFragment at inside
  rw [spell,spell] at inside
  obtain ⟨lx,rx⟩ := name_bounds op nx
  obtain ⟨ly,ry⟩ := name_bounds op ny
  rw [← decomp op xs,← decomp op ys,token_same lx ly l,token_same rx ry r]
  unfold fragmentSpelling at *
  simp only [List.flatMap_append,inside]

private theorem slice_names {R : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {xs : List ParseSymbol}
    (n : Names R name inv xs) (l r : ℕ) : Names R name inv (layerSlice xs l r) :=
  fun x hx => n x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

private theorem slice_length {xs : List ParseSymbol} {l r R : ℕ} (h : xs.length < R) :
    (layerSlice xs l r).length < R := by
  simp only [layerSlice,List.length_take,List.length_drop]
  omega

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

private def Saved (j : ℕ) :=
  j≤3 ∨ (27 ≤ j ∧ j ≤ 30) ∨ (32 ≤ j ∧ j ≤ 35) ∨ j=37 ∨ j=42 ∨ j=59

private structure RF (q : ℕ) (s t : NatState) : Prop where
  frame : Frame q s t
  saved : ∀ j, Saved j → t.mem j = s.mem j

private theorem RF.put {q : ℕ} {s : NatState} {i : ℕ} (v : ℕ) (hi : i ∈ rowCells) (h : ¬Saved i) :
    RF q s (s.put i v) := by
  refine ⟨Frame.put v (Finset.mem_union_left _ hi),?_⟩
  intro j hj
  exact Function.update_of_ne (show j ≠ i from fun e => h (e ▸ hj)) _ _

private theorem RF.trans {q : ℕ} {s t u : NatState} (h : RF q s t) (g : RF q t u) :
    RF q s u := ⟨h.frame.trans g.frame,fun j a => (g.saved j a).trans (h.saved j a)⟩

private theorem RF.make {q : ℕ} {s t : NatState} (hq : 128 ≤ q)
    (inp : t.input = s.input) (out : t.output = s.output)
    (fr : ∀ j, j ∉ NativeFragmentSplit.scratch → (j<q+10 ∨ q+19≤j) → t.mem j=s.mem j) :
    RF q s t := by
  refine ⟨⟨inp,out,?_⟩,?_⟩
  · intro j hj
    exact fr j (fun e => hj (Finset.mem_union_left _ (Finset.mem_union_left _ e)))
  · intro j hj
    unfold Saved at hj
    apply fr j _ (.inl (by omega))
    simp [NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
    omega

private theorem RF.cursor {q da db ta tb n l r u v : ℕ} {s t : NatState}
    (f : RF q s t) (h : Cursor s da db q ta tb n l r u v) :
    Cursor t da db q ta tb n l r u v := by
  constructor
  · exact (f.saved _ (by unfold Saved; omega)).trans h.first
  · exact (f.saved _ (by unfold Saved; omega)).trans h.second
  · exact (f.saved _ (by unfold Saved; omega)).trans h.remaining
  · exact (f.saved _ (by unfold Saved; omega)).trans h.temp
  · exact (f.saved _ (by unfold Saved; omega)).trans h.topA
  · exact (f.saved _ (by unfold Saved; omega)).trans h.topB
  · exact (f.saved _ (by unfold Saved; omega)).trans h.leftA
  · exact (f.saved _ (by unfold Saved; omega)).trans h.rightA
  · exact (f.saved _ (by unfold Saved; omega)).trans h.leftB
  · exact (f.saved _ (by unfold Saved; omega)).trans h.rightB

private theorem row_words {R q d : ℕ} {s : NatState} {name inv op xs a}
    (old : RowSource R q d name inv op xs a s.mem) :
    s.mem d = a.row.source ∧ s.mem (d+1) = xs.length ∧ s.mem (d+2) = (if half op then 1 else 0) ∧
      s.mem (d+4) = a.row.companion := by
  refine ⟨old.entry 0,?_,?_,old.entry 4⟩
  · exact (old.entry 1).trans old.population
  · rw [← old.mode]
    exact old.entry 2

private theorem pick_exec {R q d i j k l r : ℕ} {s : NatState} {name inv op xs a}
    (old : RowSource R q d name inv op xs a s.mem) (hq : 128 ≤ q) (hr : q+19<R)
    (len : l≤r) (legal : r≤xs.length)
    (hi : i=27 ∨ i=28) (hj : j=32 ∨ j=34) (hk : k=33 ∨ k=35)
    (di : s.mem i=d) (lj : s.mem j=l) (rk : s.mem k=r) :
    ∃ t, BEval R (pick i j k) s 5 t ∧ RF q s t ∧
      t.mem 44=a.row.source ∧ t.mem 46=xs.length ∧ t.mem 36=a.row.companion ∧ t.mem 45=l ∧ t.mem 50=r := by
  obtain ⟨e0,e1,_,e4⟩ := row_words old
  have low := old.low
  have high := old.endRow
  have src := old.rootFit
  have pl := old.planeFit
  have size := row_fit old (by omega)
  unfold pick
  simp only [assigns]
  refine ⟨_,Executes.seq (m:=1) (n:=4) (.set ?_) (.seq (m:=1) (n:=3) (.set ?_)
    (.seq (m:=1) (n:=2) (.set ?_) (.seq (m:=1) (n:=1) (.set ?_) (.seq (.set ?_) (.skip _))))),?_,?_⟩
  case refine_6 =>
    repeat' first | exact RF.put _ (by simp [rowCells,NativeFragmentSplit.scratch]) (by unfold Saved; omega)
                  | refine RF.trans ?_ (RF.put _ (by simp [rowCells,NativeFragmentSplit.scratch]) (by unfold Saved; omega))
  all_goals simp [cell,pointer,Expr.small,Expr.eval,NatState.put,Outside,Op.nat,di,lj,rk,e0,e1,e4,
    Function.update_of_ne (show i≠44 by omega),Function.update_of_ne (show i≠46 by omega),
    Function.update_of_ne (show j≠44 by omega),Function.update_of_ne (show j≠46 by omega),
    Function.update_of_ne (show j≠36 by omega),Function.update_of_ne (show k≠44 by omega),
    Function.update_of_ne (show k≠46 by omega),Function.update_of_ne (show k≠36 by omega),
    Function.update_of_ne (show k≠45 by omega),Function.update_of_ne (show d+1≠44 by omega),
    Function.update_of_ne (show d+4≠44 by omega),Function.update_of_ne (show d+4≠46 by omega)] <;> omega

private def ReadOut (op : FragmentPass) (xs : List ParseSymbol) (name : ParseSymbol → ℕ)
    (l r : ℕ) (t : NatState) : Prop :=
  let raw := layerSlice xs l r
  let split := fragmentCut op raw
  (t.mem 52,t.mem 51)=nameWord name split.left ∧ (t.mem 56,t.mem 55)=nameWord name split.right ∧
    t.mem 57≤t.mem 58 ∧ t.mem 58≤(op.apply xs).length ∧
    layerSlice (op.apply xs) (t.mem 57) (t.mem 58)=retainedFragment op raw

private theorem read_exec (split : NativeFragmentSplit.Specification)
    {R q d i j k l r : ℕ} {s : NatState} {name inv op xs a}
    (old : RowSource R q d name inv op xs a s.mem) (hq : 128 ≤ q) (hr : q+19<R)
    (len : l≤r) (legal : r≤xs.length)
    (hi : i=27 ∨ i=28) (hj : j=32 ∨ j=34) (hk : k=33 ∨ k=35)
    (di : s.mem i=d) (lj : s.mem j=l) (rk : s.mem k=r) (temp : s.mem 37=q) :
    ∃ n t, n ≤ 192*(depth a.tree+1)+57 ∧ BEval R (read i j k) s n t ∧ RF q s t ∧ ReadOut op xs name l r t := by
  obtain ⟨t,et,ft,root,pop,plane,lo,up⟩ := pick_exec old hq hr len legal hi hj hk di lj rk
  have here := row_frame ft.frame old
  have resp := split.1 op R a.row.companion q a.row.source l r a.decode name a.tree t
  dsimp only at resp
  rw [old.content] at resp
  obtain ⟨n,z,cn,ez,ll,rr,_,_,ok,end',recur,inp,out,keep⟩ :=
    resp hq hr len legal plane ((ft.saved 37 (by unfold Saved; omega)).trans temp) root lo up pop here.tree
  have h := (row_words here).2.2.1
  have low := old.low
  have high := old.endRow
  have ti := (ft.saved i (by unfold Saved; omega)).trans di
  have b : (0 : Expr).small R t.mem ∧ (cell i 2).small R t.mem := by
    simp [Expr.small,cell,pointer,Outside,Expr.eval,Op.nat,ti,h]
    split_ifs <;> omega
  refine ⟨5+(1+n),z,by omega,Executes.seq et ?_,ft.trans (RF.make hq inp out keep),ll,rr,ok,end',recur⟩
  cases op with
  | runs =>
    refine Executes.no b ?_ ez
    simp [cell,pointer,Expr.eval,Op.nat,ti,h,half]
  | half L =>
    refine Executes.yes b ?_ ez
    simp [cell,pointer,Expr.eval,Op.nat,ti,h,half]

private theorem stash_exec {q R da db ta tb n l r u v : ℕ} {s : NatState}
    (cur : Cursor s da db q ta tb n l r u v)
    (f51 : s.mem 51<R) (f52 : s.mem 52<R) (f55 : s.mem 55<R) (f56 : s.mem 56<R)
    (f57 : s.mem 57<R) (f58 : s.mem 58<R) :
    ∃ t, BEval R stash s 6 t ∧ Frame q s t ∧ Cursor t da db q ta tb n (s.mem 57) (s.mem 58) u v ∧
      t.mem 0 = s.mem 52 ∧ t.mem 1 = s.mem 51 ∧ t.mem 2 = s.mem 56 ∧ t.mem 3 = s.mem 55 ∧ t.mem 30 = s.mem 30 := by
  unfold stash
  simp only [assigns]
  refine ⟨_,Executes.seq (m:=1) (n:=5) (.set ?_) (.seq (m:=1) (n:=4) (.set ?_)
    (.seq (m:=1) (n:=3) (.set ?_) (.seq (m:=1) (n:=2) (.set ?_)
    (.seq (m:=1) (n:=1) (.set ?_) (.seq (.set ?_) (.skip _)))))),?_,?_,?_⟩
  case refine_7 =>
    repeat' first | exact Frame.put _ (by simp [scratch])
                  | refine Frame.trans ?_ (Frame.put _ (by simp [scratch]))
  case refine_8 =>
    constructor <;> simp [NatState.put,Expr.eval,cur.first,cur.second,cur.remaining,cur.temp,cur.topA,cur.topB,cur.leftB,cur.rightB]
  all_goals simp [Expr.small,Expr.eval,NatState.put,Outside] <;> omega

private theorem out_fit {R q d l r : ℕ} {s t : NatState} {name inv op xs a}
    (orig : RowSource R q d name inv op xs a s.mem)
    (hr : 2<R) (out : ReadOut op xs name l r t)
    (nxt : (op.apply xs).length < R) :
    t.mem 51<R ∧ t.mem 52<R ∧ t.mem 55<R ∧ t.mem 56<R ∧ t.mem 57<R ∧ t.mem 58<R := by
  obtain ⟨left,right,ok,end',_⟩ := out
  have fit := edge_fit (show 0 < R by omega) op (slice_names orig.names l r) (slice_length (row_fit orig hr))
  dsimp only at fit
  rw [← left,← right] at fit
  exact ⟨fit.2.1,fit.1,fit.2.2.2,fit.2.2.1,by omega,by omega⟩

private theorem mulEq (a b : Expr) : a * b = Expr.bin .mul a b := rfl
private theorem addEq (a b : Expr) : a + b = Expr.bin .add a b := rfl
private theorem natAdd (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem natMul (a b : ℕ) : Nat.mul a b = a * b := rfl

private theorem eq_value (a b : ℕ) : 1-((a-b)+(b-a)) = if a=b then 1 else 0 := by
  split <;> omega

private abbrev equalFour (s : NatState) :=
  (s.mem 0,s.mem 1)=(s.mem 52,s.mem 51) ∧ (s.mem 2,s.mem 3)=(s.mem 56,s.mem 55)

private theorem gate_value (s : NatState) :
    gate.eval s.mem = if equalFour s then s.mem 30 else 0 := by
  unfold gate eqBit
  simp only [mulEq,subOne,addEq,Expr.eval,Op.nat,natMul,natSub,natAdd,eq_value]
  simp [equalFour]
  split_ifs <;> simp_all

private theorem advance_exec {q R da db ta tb n l r u v : ℕ} {s : NatState}
    (cur : Cursor s da db q ta tb (n+1) l r u v)
    (hr : 5<R) (daF : da<R) (dbF : db<R) (depthF : n+1<R)
    (f0 : s.mem 0<R) (f1 : s.mem 1<R) (f2 : s.mem 2<R) (f3 : s.mem 3<R)
    (f30 : s.mem 30<R) (f51 : s.mem 51<R) (f52 : s.mem 52<R) (f55 : s.mem 55<R) (f56 : s.mem 56<R)
    (f57 : s.mem 57<R) (f58 : s.mem 58<R) :
    ∃ t, BEval R advance s 6 t ∧ Frame q s t ∧ Cursor t (da+5) (db+5) q ta tb n l r (s.mem 57) (s.mem 58) ∧
      t.mem 30 = if equalFour s then s.mem 30 else 0 := by
  have gh : gate.small R s.mem := by
    simp [gate,eqBit,mulEq,addEq,subOne,Expr.small,Outside] <;> omega
  unfold advance
  simp only [assigns]
  refine ⟨_,Executes.seq (m:=1) (n:=5) (.set gh) (.seq (m:=1) (n:=4) (.set ?_)
    (.seq (m:=1) (n:=3) (.set ?_) (.seq (m:=1) (n:=2) (.set ?_)
    (.seq (m:=1) (n:=1) (.set ?_) (.seq (.set ?_) (.skip _)))))),?_,?_,?_⟩
  case refine_6 =>
    repeat' first | exact Frame.put _ (by simp [scratch])
                  | refine Frame.trans ?_ (Frame.put _ (by simp [scratch]))
  case refine_7 =>
    constructor <;> simp [NatState.put,subOne,addEq,Expr.eval,Op.nat,natSub,natAdd,cur.first,cur.second,cur.remaining,cur.temp,cur.topA,cur.topB,cur.leftA,cur.rightA]
  case refine_8 => exact gate_value s
  all_goals simp [subOne,addEq,Expr.small,Expr.eval,NatState.put,Outside,cur.first,cur.second,cur.remaining] <;> omega

private theorem step_exec (split : NativeFragmentSplit.Specification)
    {R q da db ta tb l r u v : ℕ} {name inv} {xs ys : List ParseSymbol} {a : Round} {rs : List Round} {s : NatState}
    (hq : 128 ≤ q) (hr : q+19 < R) (hd : rs.length+1<R)
    (hl : l≤r) (ha : r≤xs.length) (hu : u≤v) (hb : v≤ys.length)
    (dir : Directory R q ta tb name inv s.mem da db xs ys (a::rs))
    (cur : Cursor s da db q ta tb (rs.length+1) l r u v) (bit : s.mem 30 ≤ 1) :
    ∃ i t l' r' u' v', i ≤ 192*(depth a.a.tree+1)+192*(depth a.b.tree+1)+126 ∧ BEval R step s i t ∧
      Frame q s t ∧ Cursor t (da+5) (db+5) q ta tb rs.length l' r' u' v' ∧
      l'≤r' ∧ r'≤(a.op.apply xs).length ∧ u'≤v' ∧ v'≤(a.op.apply ys).length ∧ t.mem 30 ≤ 1 ∧
      (s.mem 30=1 → layerSlice xs l r = layerSlice ys u v →
        t.mem 30=1 ∧ layerSlice (a.op.apply xs) l' r' = layerSlice (a.op.apply ys) u' v') ∧
      (t.mem 30=1 → fragmentSpelling (layerSlice (a.op.apply xs) l' r') = fragmentSpelling (layerSlice (a.op.apply ys) u' v') →
        s.mem 30=1 ∧ fragmentSpelling (layerSlice xs l r) = fragmentSpelling (layerSlice ys u v)) := by
  obtain ⟨d1,d2,tail⟩ := dir
  have daF := d1.endRow
  have dbF := d2.endRow
  obtain ⟨n1,n2⟩ := fits tail (by omega)
  obtain ⟨i,p,ci,ep,fp,outP⟩ := read_exec split d1 hq hr hl ha (.inl rfl) (.inl rfl) (.inl rfl)
    cur.first cur.leftA cur.rightA cur.temp
  obtain ⟨p51,p52,p55,p56,p57,p58⟩ := out_fit d1 (by omega) outP n1
  obtain ⟨b,eb,fb,cb,b0,b1,b2,b3,b30⟩ := stash_exec (fp.cursor cur) p51 p52 p55 p56 p57 p58
  have d2' := row_frame (fp.frame.trans fb) d2
  obtain ⟨j,c,cj,ec,fc,outC⟩ := read_exec split d2' hq hr hu hb (.inr rfl) (.inr rfl) (.inr rfl)
    cb.second cb.leftB cb.rightB cb.temp
  obtain ⟨c51,c52,c55,c56,c57,c58⟩ := out_fit d2' (by omega) outC n2
  have c0 := (fc.saved 0 (by unfold Saved; omega)).trans b0
  have c1 := (fc.saved 1 (by unfold Saved; omega)).trans b1
  have c2 := (fc.saved 2 (by unfold Saved; omega)).trans b2
  have c3 := (fc.saved 3 (by unfold Saved; omega)).trans b3
  have c30 := (fc.saved 30 (by unfold Saved; omega)).trans (b30.trans (fp.saved 30 (by unfold Saved; omega)))
  obtain ⟨t,et,ft,ct,t30⟩ := advance_exec (fc.cursor cb) (by omega) (by omega) (by omega) hd
    (by omega) (by omega) (by omega) (by omega) (by omega) c51 c52 c55 c56 c57 c58
  obtain ⟨pl,pr,plo,phi,pm⟩ := outP
  obtain ⟨cl,cr,clo,chi,cm⟩ := outC
  have gates : equalFour c ↔
      nameWord name (fragmentCut a.op (layerSlice xs l r)).left =
        nameWord name (fragmentCut a.op (layerSlice ys u v)).left ∧
      nameWord name (fragmentCut a.op (layerSlice xs l r)).right =
        nameWord name (fragmentCut a.op (layerSlice ys u v)).right := by
    unfold equalFour
    rw [c0,c1,c2,c3,pl,pr,cl,cr]
  refine ⟨i+(6+(j+6)),t,_,_,_,_,by omega,Executes.seq ep (.seq eb (.seq ec et)),
    fp.frame.trans (fb.trans (fc.frame.trans ft)),ct,plo,phi,clo,chi,?_,?_,?_⟩
  · rw [t30,c30]; split <;> omega
  · intro z same
    have pass := gates.mpr (by rw [same]; exact ⟨rfl,rfl⟩)
    rw [t30,if_pos pass,c30,pm,cm,same]
    exact ⟨z,rfl⟩
  · intro z eq
    rw [t30,c30] at z
    rw [pm,cm] at eq
    split at z
    · rename_i pass
      exact ⟨z,propagate a.op (slice_names d1.names l r) (slice_names d2.names u v)
        (gates.mp pass).1 (gates.mp pass).2 eq⟩
    · contradiction

private def token (name : ParseSymbol → ℕ) (xs : List ParseSymbol) (l r : ℕ) :=
  if l<r then topTag name xs else 0

private theorem token_spec {name inv} {R : ℕ} {xs : List ParseSymbol}
    (names : Names R name inv xs) (single : xs.length ≤ 1)
    {l r : ℕ} (lo : l≤r) (hi : r≤xs.length) :
    token name xs l r = topTag name (layerSlice xs l r) ∧
    (if token name xs l r = 0 then [] else [inv (token name xs l r - 1)]) = layerSlice xs l r := by
  by_cases e : l=r
  · subst r; simp [token,layerSlice,topTag]
  · have h1 : l=0 := by omega
    have h2 : r=1 := by omega
    subst l r
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      simp [token,topTag,layerSlice,(names x (by simp)).2]

private theorem terminal_exec {R q tag : ℕ} {s : NatState} {name inv xs}
    (old : Terminal R q tag name inv xs s.mem) (hr : q+19<R)
    {i j a dst l r : ℕ} (hi : i=32 ∨ i=34) (hj : j=33 ∨ j=35) (ha : a=42 ∨ a=59)
    (di : s.mem i = l) (dj : s.mem j = r) (da : s.mem a = tag) (lo : l≤r) (up : r≤xs.length) :
    BEval R (terminal i j a dst) s 2 (s.put dst (token name xs l r)) ∧ token name xs l r < R := by
  have tagLo := old.low
  have tagHi := old.high
  have one := old.single
  have val : s.mem tag<R := by
    rw [old.stored]
    have n := old.names
    cases xs with
    | nil => change 0<R; omega
    | cons x xs => exact (n x (by simp)).1
  have ok : (reg i).small R s.mem ∧ (reg j).small R s.mem := by
    simp [Expr.small,Outside,di,dj]; omega
  unfold terminal token
  split
  · rename_i good
    rw [← old.stored,← da]
    refine ⟨Executes.yes ok ?_ (.set ?_),by rwa [da]⟩
    · simpa [Expr.eval,di,dj] using good
    · simp [Expr.small,Expr.eval,Outside,da,val]; omega
  · refine ⟨Executes.no ok ?_ (.set ?_),by omega⟩
    · simp [Expr.eval,di,dj]; omega
    · change 0<R; omega

private theorem finish_exec {R q da db ta tb l r u v : ℕ} {name inv} {xs ys : List ParseSymbol} {s : NatState}
    (hr : q+19 < R)
    (hl : l≤r) (ha : r≤xs.length) (hu : u≤v) (hb : v≤ys.length)
    (d1 : Terminal R q ta name inv xs s.mem) (d2 : Terminal R q tb name inv ys s.mem)
    (cur : Cursor s da db q ta tb 0 l r u v) (bit : s.mem 30 ≤ 1) :
    ∃ t, BEval R finish s 5 t ∧ Frame q s t ∧ t.mem 30 ≤ 1 ∧
      (s.mem 30=1 → layerSlice xs l r = layerSlice ys u v → t.mem 30=1) ∧
      (t.mem 30=1 → s.mem 30=1 ∧ fragmentSpelling (layerSlice xs l r) = fragmentSpelling (layerSlice ys u v)) := by
  obtain ⟨e0,v0⟩ := terminal_exec (dst:=0) d1 hr (.inl rfl) (.inl rfl) (.inl rfl)
    cur.leftA cur.rightA cur.topA hl ha
  let t := s.put 0 (token name xs l r)
  have f0 : Frame q s t := Frame.put _ (by simp [scratch])
  obtain ⟨e1,v1⟩ := terminal_exec (dst:=1) (terminal_frame f0 d2) hr (.inr rfl) (.inr rfl) (.inr rfl)
    (show t.mem 34 = u from cur.leftB) (show t.mem 35 = v from cur.rightB)
    (show t.mem 59 = tb from cur.topB) hu hb
  let z := t.put 1 (token name ys u v)
  have f1 : Frame q t z := Frame.put _ (by simp [scratch])
  have test : (reg 30*eqBit (reg 0) (reg 1)).small R z.mem := by
    simp [eqBit,mulEq,addEq,subOne,Expr.small,Outside,z,t,NatState.put] <;> omega
  refine ⟨_, Executes.seq e0 (.seq e1 (.set test)),f0.trans (f1.trans (Frame.put _ (by simp [scratch]))),?_⟩
  obtain ⟨ax,bx⟩ := token_spec d1.names d1.single hl ha
  obtain ⟨ay,by'⟩ := token_spec d2.names d2.single hu hb
  simp only [NatState.put,Function.update_self,eqBit,mulEq,subOne,addEq,Expr.eval,Op.nat,natMul,natSub,natAdd]
  simp [t,NatState.put,eq_value]
  by_cases eq : token name xs l r = token name ys u v
  · have same : layerSlice xs l r = layerSlice ys u v := bx.symm.trans (by rw [eq]; exact by')
    simp [eq,bit,same]
  · have different : layerSlice xs l r ≠ layerSlice ys u v := fun e => eq (by rw [ax,ay,e])
    simp [eq,different]

private theorem loop_exec (split : NativeFragmentSplit.Specification)
    {R q da db ta tb l r u v : ℕ} {name inv} {xs ys : List ParseSymbol} {rs : List Round} {s : NatState}
    (hq : 128 ≤ q) (hr : q+19 < R) (hd : rs.length<R)
    (hl : l≤r) (ha : r≤xs.length) (hu : u≤v) (hb : v≤ys.length)
    (dir : Directory R q ta tb name inv s.mem da db xs ys rs)
    (cur : Cursor s da db q ta tb rs.length l r u v) (bit : s.mem 30 ≤ 1) :
    ∃ i m t, i+6 ≤ work rs ∧ BEval R loop s i m ∧ BEval R finish m 5 t ∧ Frame q s t ∧ t.mem 30 ≤ 1 ∧
      (s.mem 30=1 → layerSlice xs l r = layerSlice ys u v → t.mem 30=1) ∧
      (t.mem 30=1 → s.mem 30=1 ∧ fragmentSpelling (layerSlice xs l r) = fragmentSpelling (layerSlice ys u v)) := by
  induction rs generalizing da db xs ys l r u v s with
  | nil =>
    obtain ⟨t,e,result⟩ := finish_exec hr hl ha hu hb dir.1 dir.2 cur bit
    refine ⟨1,s,t,by decide,Executes.stop ?_ ?_,e,result⟩
    all_goals simp [Expr.small,Expr.eval,Outside,cur.remaining] <;> omega
  | cons a rs ih =>
    obtain ⟨i,t,l',r',u',v',ci,ei,fr,ct,lo,hi,lo',hi',small,forward,backward⟩ :=
      step_exec split hq hr hd hl ha hu hb dir cur bit
    rw [List.length_cons] at hd
    obtain ⟨j,m,z,cj,ej,done',fz,bit',fz1,bz1⟩ :=
      ih (by omega) lo hi lo' hi' (directory_frame fr dir.2.2) ct small
    refine ⟨1+i+j,m,z,?_,Executes.more ?_ ?_ ei ej,done',fr.trans fz,bit',?_,?_⟩
    · rw [work]; omega
    · simp [Expr.small,Outside,cur.remaining,hd] <;> omega
    · simp [Expr.eval,cur.remaining]
    · intro one same
      exact (forward one same).elim fz1
    · intro one
      exact (bz1 one).elim backward

private theorem letter_spell (xs : List ℕ) :
    fragmentSpelling (xs.map ParseSymbol.letter) = xs := by
  unfold fragmentSpelling
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ParseSymbol.spell,ih]

theorem solution : NativeFragmentSplit.Specification → Natural := by
  intro split
  constructor
  · intro R q da db ta tb l r u v name inv a b rs s hq hr hd hl ha hu hb dir cur
    let t := s.put 30 1
    have ft : Frame q s t := Frame.put _ (by simp [scratch])
    have ct : Cursor t da db q ta tb rs.length l r u v :=
      ⟨cur.first,cur.second,cur.remaining,cur.temp,cur.topA,cur.topB,cur.leftA,cur.rightA,cur.leftB,cur.rightB⟩
    have one : t.mem 30=1 := rfl
    obtain ⟨i,m,z,ci,e,f,fr,small,yes,no⟩ :=
      loop_exec split hq hr hd hl (by simpa using ha) hu (by simpa using hb) (directory_frame ft dir) ct (by omega)
    refine ⟨1+(i+5),z,by omega,Executes.seq (.set ?_) (.seq e f),?_,ft.trans fr⟩
    · change 1<R; omega
    · simp only [layerSlice,←List.map_drop,←List.map_take,letter_spell] at yes no
      split
      · rename_i eq
        apply yes one
        rw [eq]
      · rename_i ne
        have : z.mem 30 ≠ 1 := fun e => ne (no e).2
        omega
  · have hread (i j k : ℕ) (hi : i<64) (hj : j<64) (hk : k<64) : (NativeLiteralSliceEqual.read i j k).room := by
      unfold NativeLiteralSliceEqual.read pick
      simp only [assigns,Cmd.room,Expr.need,cell,pointer,addEq]
      refine ⟨?_,?_,split.2 _,split.2 _⟩ <;> decide
    unfold program loop step
    refine ⟨?_,⟨?_,hread _ _ _ (by decide) (by decide) (by decide),?_,
      hread _ _ _ (by decide) (by decide) (by decide),?_⟩,?_⟩
    all_goals try simp only [stash,advance,finish,terminal,assigns,Cmd.room]
    all_goals decide
