-- Prove2me | solution 1 for DynApproxIdx.Main.native_execute_patch_window_with_origin
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T11:45:58.875402+00:00
-- url     : https://prove2.me/submissions/d40bb0a6-19a6-4b55-ad41-d7cad922be4b

import Definitions.hex_2d.hex_fe.Def_DynApproxIdx_Main_NativeExecutePatchWindowOrigin
import Theorems.hex_fc.hex_b5.Thm_DynApproxIdx_Main_native_commit_emitted_patch_window
import Theorems.hex_64.hex_0a.Thm_DynApproxIdx_Main_native_local_parse_patch_emission_with_origin
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_7c.hex_73.Thm_DynApproxIdx_Main_native_compressed_run_boundaries
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
section LoadRoot
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena FixedScaleController DirectoryParseRepair DualPatchFringes
open NativeRunBoundaries NativeInternedParsePass NativeNumericFormation NativeNumericBatch OrderedNameTable NativeFragmentSplit NativePatchWindowLoad
open RangeTree.RAM.Expr (reg)
private def Frozen (s d : NatState) := ∀i,128 ≤ i → d.mem i=s.mem i
private abbrev Assigns := List (ℕ×Expr×ℕ)
private def vals (a : Assigns) (s : NatState) : NatState := a.foldl (fun u x=>u.put x.1 x.2.2) s
private def ops (a : Assigns) := NativeFragmentSplit.assigns (a.map (fun x=>(x.1,x.2.1)))
private def Allowed (R : ℕ) (s : NatState) (a : Assigns) := ∀x∈a,(x.1<64) ∧ ∀d:NatState,Frozen s d →
  x.2.1.small R d.mem ∧ x.2.1.eval d.mem=x.2.2
private theorem lputEq (s : NatState) (r v j : ℕ) (h:j≠r) : (s.put r v).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne h]
private theorem evalPlan {R s} (a : Assigns) (ok : Allowed R s a) (d : NatState) (same : Frozen s d) :
    BEval R (ops a) d a.length (vals a d) := by
  induction a generalizing d with
  | nil => exact .skip _
  | cons h t ih =>
    have ⟨tiny,valid⟩:=ok h (by simp)
    have ⟨v,e⟩:=valid d same
    have put : BEval R (.set h.1 h.2.1) d 1 (d.put h.1 h.2.2) := e ▸ Executes.set v
    have tail:=ih (fun x inc=>ok x (List.mem_cons_of_mem _ inc)) (d.put h.1 h.2.2) (fun i hi=>(lputEq _ _ _ _ (by omega)).trans (same i hi))
    obtain ⟨r,expr,n⟩:=h
    change BEval _ (.seq (.set r expr) (ops t)) d (t.length+1) (vals t (d.put r n))
    rw [Nat.add_comm t.length 1];exact .seq put tail
private theorem valuesKeep (a : Assigns) (s : NatState) : (vals a s).input=s.input ∧ (vals a s).output=s.output ∧
    ∀i,(∀x∈a,x.1≠i) → (vals a s).mem i=s.mem i := by
  induction a generalizing s with
  | nil => exact ⟨rfl,rfl,fun _ _=>rfl⟩
  | cons h t ih =>
    have ⟨ip,ot,keep⟩:=ih (s.put h.1 h.2.2)
    exact ⟨ip,ot,fun i hi=>(keep _ (fun x hx=>hi _ (List.mem_cons_of_mem _ hx))).trans (lputEq _ _ _ _ (hi _ (by simp)).symm)⟩
private theorem loaded (a : Assigns) (s : NatState) (uniq : (a.map Prod.fst).Nodup) {x} (mem : x∈a) : (vals a s).mem x.1=x.2.2 := by
  induction a generalizing s with
  | nil => cases mem
  | cons h t ih =>
    have ⟨absent,uniq'⟩:=List.nodup_cons.mp uniq
    rcases List.mem_cons.mp mem with rfl|inT
    · have h:= (valuesKeep t (s.put x.1 x.2.2)).2.2 x.1 (fun z hz eq=>absent (List.mem_map.mpr ⟨z,hz,eq⟩))
      exact h.trans (by simp [NatState.put])
    · exact ih (s.put h.1 h.2.2) uniq' inT
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R x : ℕ} (s : NatState) (fit : x<R) : V R s (.lit x) x := ⟨fit,rfl⟩
private theorem loptionKeep {B R top r : ℕ} (a : Table) (s d : NatState)
    (old : optionPlaced B R top s r a) (root:d.mem r=s.mem r) (same : ∀i,128 ≤ i → d.mem i=s.mem i) : optionPlaced B R top d r a := by
  have keep (b : Bin) (p : ℕ) (h:placed B R top s.mem p b) : placed B R top d.mem p b := by
    induction b generalizing p with
    | tip k n =>
      obtain ⟨lo,hi,row,tail⟩:=h
      refine ⟨lo,hi,?_,tail⟩
      intro i
      rw [same _ (by omega),same (p+5) (by omega),same (p+6) (by omega),row i]
    | fork deg a b ha hb =>
      obtain ⟨lo,hi,row,pa,pb⟩:=h
      refine ⟨lo,hi,?_,?_,?_⟩
      · intro i
        rw [same _ (by omega),same (p+5) (by omega),same (p+6) (by omega),row i]
      · rw [same (p+5) (by omega)];exact ha _ pa
      · rw [same (p+6) (by omega)];exact hb _ pb
  cases a with
  | none => exact root.trans old
  | some a => change placed _ _ _ _ (d.mem r) _;rw [root];exact keep _ _ old

private theorem edgeLen (a : Edge) : (one a).length=a.toList.length := by simp [one]

private theorem prep (R B top last U src root : ℕ) (which : Window) (w : ℕ→ℕ) (side : ℕ→Bool) (mode : Pass) (a b : Edge)
    (xs : List ℕ) (t : Table) (s : NatState) (ok : Input R B top last U src root which w side mode a b xs t s) :
  ∃ d,BEval R (load which) s 7 d ∧ NativePatchEmission.Input R B top src last w side mode a b xs t d ∧
    d.input=s.input ∧ d.output=s.output ∧ (∀i,i∉changed → d.mem i=s.mem i) ∧ d.mem 50=root := by
  let n:=(narrow a b xs).length
  let A:Assigns:=[(1,loadWord (header+10),B),(6,loadWord (header+8),top),(50,loadWord (header+9),root),
    (58,loadWord (startField which),src),(57,loadWord (startField which+1),src+3*n),(59,loadWord (limitField which),last),(60,loadWord (limitField which),last)]
  let d:=vals A s
  obtain ⟨bFit,radix,big⟩:=ok.radix
  have lo:=ok.topLo
  obtain ⟨heap,sourceFit,lastFit⟩:=ok.capacity
  obtain ⟨argB,argT,argR,argL⟩:=ok.control
  change src+9*n ≤ last at sourceFit
  have rootFit : root < R := by
    have tree:=ok.tree
    cases t with
    | none =>
      change (s.put 50 root).mem 50=0 at tree
      simp [NatState.put] at tree
      omega
    | some a =>
      have lo : (s.put 50 root).mem 50+13 ≤ top := by cases a <;> exact tree.2.1
      simp [NatState.put] at lo
      omega
  have len : n=a.toList.length+xs.length+b.toList.length := by simp [n,narrow,edgeLen,Nat.add_assoc]
  have al : a.toList.length≤1 := by cases a <;> simp
  have start : s.mem (startField which)=src := ok.window.1.trans ok.source.symm
  have stop : s.mem (startField which+1)=src+3*n := by rw [ok.window.2.1,ok.source,len];have h:=ok.middle;omega
  have memory (i : ℕ) (hi:128 ≤ i) (addr:i<R) (x : ℕ) (hit:s.mem i=x) (fit:x<R) (z : NatState) (same : Frozen s z) : V R z (loadWord i) x := by
    have eq : z.mem i=x := (same i hi).trans hit
    exact ⟨⟨addr,.inr hi,eq.trans_lt fit⟩,eq⟩
  have fieldLo : 151 ≤ startField which := by cases which <;> decide
  have fieldHi : startField which+1 ≤ 154 := by cases which <;> decide
  have limLo : 156 ≤ limitField which := by cases which <;> decide
  have limHi : limitField which ≤ 157 := by cases which <;> decide
  have ctlFit := ok.headerFit
  have hR : Allowed R s A := by
    intro x hx
    simp only [A,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨by dsimp only;decide,?_⟩;intro z same
    · exact memory (header+10) (by decide) (by change 138<R;omega) B argB radix z same
    · exact memory (header+8) (by decide) (by change 136<R;omega) top argT (by omega) z same
    · exact memory (header+9) (by decide) (by change 137<R;omega) root argR rootFit z same
    · exact memory (startField which) (by omega) (by omega) src start (by omega) z same
    · exact memory (startField which+1) (by omega) (by omega) _ stop (by omega) z same
    · exact memory (limitField which) (by omega) (by omega) last argL lastFit z same
    · exact memory (limitField which) (by omega) (by omega) last argL lastFit z same
  obtain ⟨di,doo,free⟩:=valuesKeep A s
  have effect : BEval R (load which) s 7 d := evalPlan A hR s (fun _ _=>rfl)
  have uniq : (A.map Prod.fst).Nodup := by change ([1,6,50,58,57,59,60]:List ℕ).Nodup;decide
  have value (r : ℕ) (e : Expr) (x : ℕ) (h:(r,e,x)∈A) : d.mem r=x := loaded A s uniq h
  have memD (i : ℕ) (h:i∉changed) : d.mem i=s.mem i := by
    apply free i
    intro x hx eq
    apply h
    have : i∈A.map Prod.fst := List.mem_map.mpr ⟨x,hx,eq⟩
    simp [A] at this
    simp [changed]
    tauto
  have above (i : ℕ) (a:128 ≤ i) : d.mem i=s.mem i := memD i (by simp [changed];omega)
  have r50 : d.mem 50=root := value 50 (loadWord (header+9)) root (by simp [A])
  have t' : optionPlaced B R top d 50 t := loptionKeep t _ _ ok.tree (r50.trans (by simp [NatState.put]))
    (fun i h=>(above i h).trans (lputEq _ _ _ _ (by omega)).symm)
  have win : wordsAt d.mem src (source w side (narrow a b xs)) := by
    have old := ok.window.2.2
    rw [←ok.source] at old
    exact fun i hi=>(above _ (by have :=ok.source;have :=ok.middle;omega)).trans (old i hi)
  obtain ⟨lf,words,mass,nc⟩:=ok.symbols
  refine ⟨d,effect,⟨⟨bFit,radix,big,lf,words,mass,nc,lo,heap,sourceFit,lastFit,?_,?_,?_,?_,?_,?_,t',win⟩,?_⟩,di,doo,memD,r50⟩
  · exact value 1 (loadWord (header+10)) B (by simp [A])
  · exact value 6 (loadWord (header+8)) top (by simp [A])
  · exact value 58 (loadWord (startField which)) src (by simp [A])
  · exact value 57 (loadWord (startField which+1)) (src+3*n) (by simp [A])
  · exact value 59 (loadWord (limitField which)) last (by simp [A])
  · exact value 60 (loadWord (limitField which)) last (by simp [A])
  · intro hm
    obtain ⟨expand,fill,r62,r63⟩:=ok.runBounds hm
    exact ⟨expand,fill,(memD 62 (by decide)).trans r62,(memD 63 (by decide)).trans r63⟩

private theorem loadRoom (which : Window) : (NativePatchWindowLoad.load which).room := by
  cases which <;> dsimp [NativePatchWindowLoad.load,NativePatchWindowLoad.fields,assigns,loadWord,Cmd.room,Expr.need,startField,limitField,header,oldSpan,newSpan] <;> decide
end LoadRoot
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena FixedScaleController NativePatchWindowLoad NativeRunBoundaries NativeInternedParsePass
open NativeNumericFormation NativeNumericBatch NativePatchEmission NumericParsePass OrderedNameTable NativeExecutePatchWindow
open NativePatchWindowCommit (topField rootField)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000


private theorem rootsSame {B R top m m' p} (a : Bin) (ok : placed B R top m p a)
    (same : ∀ i, 128 ≤ i → i<top → m' i=m i) : SignatureProvenance.roots m' p a=SignatureProvenance.roots m p a := by
  induction a generalizing p with
  | tip k n => rfl
  | fork deg a b ia ib =>
    obtain ⟨lo,hi,row,ha,hb⟩ := ok
    simp only [SignatureProvenance.roots]
    rw [same (p+5) (by omega) (by omega),same (p+6) (by omega) (by omega),ia ha,ib hb]
private theorem optSame {B R top} (x : Table) (s d : NatState) (p : optionPlaced B R top s 50 x)
    (mem : d.mem 50=s.mem 50) (heap : ∀j,128 ≤ j → j<top → d.mem j=s.mem j) :
    SignatureProvenance.optional d 50 x=SignatureProvenance.optional s 50 x := by
  cases x with
  | none => rfl
  | some t => change SignatureProvenance.roots _ (d.mem 50) _=SignatureProvenance.roots _ (s.mem 50) _;rw [mem];exact rootsSame _ p heap
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private def Progress {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n slack : ℕ) :=
  (∀j<n,¬IsCompleted P (run P ω s j)) ∧ ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑n+↑slack

private theorem join {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m x y : ℕ)
    (a : Progress P ω s n x) (b : Progress P ω (run P ω s n) m y) :
    Progress P ω s (n+m) (x+y) := by
  refine ⟨?_,?_⟩
  · intro j hj
    by_cases small:j<n
    · exact a.1 _ small
    rw [show j=n+(j-n) by omega,splitTime]
    exact b.1 _ (by omega)
  · intro j hj
    by_cases small:j ≤ n
    · have h1 : (↑n:ℕ∞) ≤ ↑(n+m) := by exact_mod_cast (show n ≤ n+m by omega)
      have h2 : (↑x:ℕ∞) ≤ ↑(x+y) := by exact_mod_cast (show x ≤ x+y by omega)
      exact (a.2 _ small).trans (add_le_add (add_le_add le_rfl h1) h2)
    rw [show j=n+(j-n) by omega,splitTime]
    calc
      _ ≤ usedCells (run P ω s n)+↑m+↑y := b.2 _ (by omega)
      _ ≤ usedCells s+↑n+↑x+↑m+↑y := add_le_add (add_le_add (a.2 _ le_rfl) le_rfl) le_rfl
      _ = _ := by push_cast;abel

private theorem optionKeep {B R top r : ℕ} (a : Table) (s d : NatState)
    (old : optionPlaced B R top s r a) (root:d.mem r=s.mem r) (same : ∀i,128 ≤ i → d.mem i=s.mem i) : optionPlaced B R top d r a := by
  have keep (b : Bin) (p : ℕ) (h:placed B R top s.mem p b) : placed B R top d.mem p b := by
    induction b generalizing p with
    | tip k n =>
      obtain ⟨lo,hi,row,tail⟩:=h
      refine ⟨lo,hi,?_,tail⟩
      intro i
      rw [same _ (by omega),same (p+5) (by omega),same (p+6) (by omega),row i]
    | fork deg a b ha hb =>
      obtain ⟨lo,hi,row,pa,pb⟩:=h
      refine ⟨lo,hi,?_,?_,?_⟩
      · intro i
        rw [same _ (by omega),same (p+5) (by omega),same (p+6) (by omega),row i]
      · rw [same (p+5) (by omega)];exact ha _ pa
      · rw [same (p+6) (by omega)];exact hb _ pb
  cases a with
  | none => exact root.trans old
  | some a => change placed _ _ _ _ (d.mem r) _;rw [root];exact keep _ _ old

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem observed {w : ℕ} (s : Config w) : Matches (SignatureArena.observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem progress {w : ℕ} {P : Program} {ω : ℕ→BitVec w} {s : Config w} {n : ℕ}
    (o : ∀j<n,¬IsCompleted P (run P ω s j)) (b : ∀j ≤ n,usedCells (run P ω s j) ≤ usedCells s+↑j) :
    Progress P ω s n 0 := ⟨o,fun i hi=>by simpa using (b i hi).trans (add_le_add le_rfl (by exact_mod_cast hi))⟩

private theorem joinCoin {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n m : ℕ)
    (a : ∀i ≤ n,(run P ω s i).coinPos=s.coinPos)
    (b : ∀i ≤ m,(run P ω (run P ω s n) i).coinPos=(run P ω s n).coinPos) :
    ∀i ≤ n+m,(run P ω s i).coinPos=s.coinPos := by
  intro i hi
  by_cases first:i ≤ n
  · exact a i first
  rw [show i=n+(i-n) by omega,splitTime]
  exact (b _ (by omega)).trans (a n le_rfl)

private theorem rows_length (ids : List ℕ) : (rows ids).length ≤ ids.length := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    cases hr : rows xs with
    | nil => simp [rows,hr]
    | cons rr rs =>
      obtain ⟨y,n⟩ := rr
      rw [hr] at ih
      simp only [rows,hr]
      split <;> simp only [List.length_cons] at * <;> omega
private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (halfItems side ids).length ≤ ids.length := by
  induction ids using halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [halfItems,if_neg fail];simp only [List.length_cons] at *;omega
private theorem frontSize (k : ℕ) (ls : List Row) : (front k ls).length=ls.length := by cases ls <;> rfl
private theorem backSize (k : ℕ) (ls : List Row) : (back k ls).length=ls.length := by
  induction ls with
  | nil => rfl
  | cons p ls ih => cases ls with | nil => rfl | cons a t => exact congrArg (·+1) ih
private theorem rowBound (a b : Edge) (xs : List ℕ) :
    (runItems (expanded a b xs)).length=(runItems (narrow a b xs)).length := by
  simp only [runItems,List.length_map,native_compressed_run_boundaries.2,backSize,frontSize]
private theorem outputCount (mode : Pass) (a b : Edge) (xs : List ℕ) (side : ℕ→Bool) :
    (items mode side (logical mode a b xs)).length ≤ (narrow a b xs).length := by
  cases mode with
  | runs => change (runItems (expanded a b xs)).length ≤ _;rw [rowBound];simpa [runItems] using rows_length (narrow a b xs)
  | pairs => exact half_length side (narrow a b xs)

theorem solution : NativeExecutePatchWindowOrigin.Spec := by
  intro σ bits B top last U src root pc which w side mode a b xs t L ss left right S P ω c n N rows out target ok model names leftOK rightOK widths flags wide0 wide1 wide2 enter here
  let s:=SignatureArena.observe c
  obtain ⟨d,tr,ready,di,doo,frame0,d50⟩:=prep (cap σ) B top last U src root which w side mode a b xs t s ok
  obtain ⟨k,kt,kpc,kmatch,kinside,kpeak⟩:=native_command_link _ (loadRoom which) σ bits wide0 s d 7 tr P ω pc c enter (leftAt here) (observed c)
  let u:=run P ω c k
  have rest:=afterAt (A:=(loadCmd which).emit.code pc) (B:=(NativePatchEmission.program mode).emit.code (emissionAt pc which) ++ (putCmd which).emit.code (commitAt pc which mode)) here
  rw [blen] at rest
  change At P (emissionAt pc which) _ at rest
  have tail:=afterAt (A:=(NativePatchEmission.program mode).emit.code (emissionAt pc which)) (B:=(putCmd which).emit.code (commitAt pc which mode)) rest
  rw [blen] at tail
  change At P (commitAt pc which mode) _ at tail
  have reg (i : ℕ) (hi:i<64) : (SignatureArena.observe u).mem i=d.mem i := kmatch.mem i (.inl hi)
  have high (i : ℕ) (hi:128 ≤ i) : (SignatureArena.observe u).mem i=d.mem i := kmatch.mem i (.inr hi)
  have srcLow : 128 ≤ src := by
    have h:=ok.middle
    have hh:=ok.source
    have la : a.toList.length ≤ 1 := by cases a <;> simp
    omega
  have linked : NativePatchEmission.Input (cap σ) B top src last w side mode a b xs t (SignatureArena.observe u) := by
    obtain ⟨⟨bFit,bR,bLo,nFit,idsOK,massOK,nc,tlo,gap,room,lFit,r1,r6,r58,r57,r59,r60,tree,array⟩,runs⟩:=ready
    refine ⟨⟨bFit,bR,bLo,nFit,idsOK,massOK,nc,tlo,gap,room,lFit,(reg 1 (by decide)).trans r1,(reg 6 (by decide)).trans r6,
      (reg 58 (by decide)).trans r58,(reg 57 (by decide)).trans r57,(reg 59 (by decide)).trans r59,(reg 60 (by decide)).trans r60,
      optionKeep t _ _ tree (reg 50 (by decide)) high,fun i hi=>(high _ (by omega)).trans (array i hi)⟩,?_⟩
    intro h
    obtain ⟨a,b,c,e⟩:=runs h
    exact ⟨a,b,(reg 62 (by decide)).trans c,(reg 63 (by decide)).trans e⟩
  obtain ⟨m,words,L',mt,wt,mpc,post,prefix_,model',spell,len,measure,mi,mo,morg,mframe,minside,mpeak⟩:=
    native_local_parse_patch_emission_with_origin σ bits B top src last w side mode a b xs t L ss left right S P ω (emissionAt pc which) u
      wide1 kpc (leftAt rest) linked model names leftOK rightOK widths flags
  let v:=run P ω u m
  let z:=SignatureArena.observe v
  obtain ⟨g6,g59,g61,trOut,data⟩:=post
  let start:=z.mem 61
  let root':=z.mem 50
  have heap : top+wordCharge N*n < src := ok.capacity.1
  have capEnd : src+9*n ≤ last := ok.capacity.2.1
  have rowCap : rows.length ≤ n := outputCount mode a b xs side
  have placedAfter : src+3*n ≤ start := by change start+6*rows.length=last at g61;omega
  have lFit:=ok.capacity.2.2
  change words ≤ wordCharge N*n at wt
  change m ≤ ((NativePatchEmission.program mode).emit.size+2)*(work N n+7) at mt
  change k ≤ ((loadCmd which).emit.size+2)*7 at kt
  have topFit : top+words < cap σ := by omega
  have rootFit : root' < cap σ := by
    generalize he:(pack t rows).2=t' at trOut
    cases t' with
    | none => have ra:root'=0 := trOut;omega
    | some a =>
      have lo : root'+13 ≤ top+words := by cases a <;> exact trOut.2.1
      omega
  obtain ⟨g,write,atTop,atRoot,atStart,atCount,gi,go,gframe⟩:=native_commit_emitted_patch_window.1 (cap σ) (top+words) root' start last rows.length which z ok.headerFit
    topFit rootFit ok.capacity.2.2 g61 g6 rfl rfl g59
  obtain ⟨l,lt,lpc,lmatch,linside,lpeak⟩:=native_command_link _ (native_commit_emitted_patch_window.2 which) σ bits wide2 z g 4 write P ω (commitAt pc which mode) v mpc tail (observed v)
  change l ≤ ((putCmd which).emit.size+2)*4 at lt
  let q:=run P ω v l
  have keep (i : ℕ) (ho:Outside 64 i) (h1:i≠topField) (h2:i≠rootField) (h3:i≠startField which) (h4:i≠startField which+1) :
      (SignatureArena.observe q).mem i=z.mem i := (lmatch.mem i ho).trans (gframe i h1 h2 h3 h4)
  have p1 := progress (fun i hi=>(kinside i hi).2.2) (fun i hi=>(kpeak i hi).2)
  have p2 := progress (fun i hi=>(minside i hi).2.2) (fun i hi=>(mpeak i hi).2)
  have p3 := progress (fun i hi=>(linside i hi).2.2) (fun i hi=>(lpeak i hi).2)
  have p23 := join P ω u m l 0 0 p2 p3
  have p123 := join P ω c k (m+l) 0 (0+0) p1 p23
  have coins23 := joinCoin P ω u m l (fun i hi=>(mpeak i hi).1) (fun i hi=>(lpeak i hi).1)
  have coins123 := joinCoin P ω c k (m+l) (fun i hi=>(kpeak i hi).1) coins23
  have total : k+(m+l) ≤ budget which mode N n := by unfold budget;omega
  have fLo : 151 ≤ startField which := by cases which <;> decide
  refine ⟨k+(m+l),words,start,root',L',z,total,wt,prefix_,model',spell,len,measure,rowCap,placedAfter,g61,?_⟩
  dsimp only
  rw [splitTime P ω c k (m+l),splitTime P ω u m l]
  refine ⟨lpc,(lmatch.mem _ (.inr (by decide))).trans atTop,(lmatch.mem _ (.inr (by decide))).trans atRoot,
    (lmatch.mem _ (.inr (by omega))).trans atStart,(lmatch.mem _ (.inr (by omega))).trans atCount,rfl,trOut,?_,data,keep,
    lmatch.input.trans (gi.trans (mi.trans (kmatch.input.trans di))),lmatch.output.trans (go.trans (mo.trans (kmatch.output.trans doo))),
    ?_,p123.1,fun i hi=>⟨coins123 i hi,by simpa using p123.2 i hi⟩⟩
  · intro j hj lt
    have treeD : optionPlaced B (cap σ) top d 50 t := ready.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1:=morg j hj lt
    rw [optSame t d (SignatureArena.observe u) treeD (reg 50 (by decide)) (fun i hi _=>high i hi)] at h1
    rwa [optSame t (s.put 50 root) d ok.tree (d50.trans (by simp [NatState.put])) (fun i hi _=>(frame0 i (by simp [changed];omega)).trans (putEq _ _ _ _ (by omega)).symm)] at h1
  intro i outside nr other arena scratch h1 h2 h3 h4
  exact (BitVec.eq_of_toNat_eq (keep i outside h1 h2 h3 h4)).trans ((mframe i outside other arena scratch).trans
    (BitVec.eq_of_toNat_eq ((kmatch.mem i outside).trans (frame0 i nr))))
