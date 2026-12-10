-- Prove2me | solution 1 for DynApproxIdx.Main.native_emit_and_publish_patch_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:22:46.779684+00:00
-- url     : https://prove2.me/submissions/f59d6bb2-599f-4040-b809-e98e16980877

import Definitions.hex_a7.hex_8e.Def_DynApproxIdx_Main_NativeExecutePatchWindow
import Theorems.hex_76.hex_fd.Thm_DynApproxIdx_Main_native_load_serialized_patch_window
import Theorems.hex_fc.hex_b5.Thm_DynApproxIdx_Main_native_commit_emitted_patch_window
import Theorems.hex_65.hex_b1.Thm_DynApproxIdx_Main_native_local_parse_patch_emission
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_7c.hex_73.Thm_DynApproxIdx_Main_native_compressed_run_boundaries
open DynBrooks DynApproxIdx.Main RangeTree.RAM SignatureArena FixedScaleController NativePatchWindowLoad NativeRunBoundaries NativeInternedParsePass
open NativeNumericFormation NativeNumericBatch NativePatchEmission NumericParsePass OrderedNameTable NativeExecutePatchWindow
open NativePatchWindowCommit (topField rootField)
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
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

theorem solution : NativeExecutePatchWindow.Spec := by
  intro σ bits B top last U src root pc which w side mode a b xs t L ss left right S P ω c n N rows out target ok model names leftOK rightOK widths flags wide0 wide1 wide2 enter here
  let s:=SignatureArena.observe c
  obtain ⟨d,tr,ready,di,doo,frame0⟩:=native_load_serialized_patch_window.1 (cap σ) B top last U src root which w side mode a b xs t s ok
  obtain ⟨k,kt,kpc,kmatch,kinside,kpeak⟩:=native_command_link _ (native_load_serialized_patch_window.2.1 which) σ bits wide0 s d 7 tr P ω pc c enter (leftAt here) (observed c)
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
  obtain ⟨m,words,L',mt,wt,mpc,post,prefix_,model',spell,len,measure,mi,mo,mframe,minside,mpeak⟩:=
    native_local_parse_patch_emission.2 σ bits B top src last w side mode a b xs t L ss left right S P ω (emissionAt pc which) u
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
    (lmatch.mem _ (.inr (by omega))).trans atStart,(lmatch.mem _ (.inr (by omega))).trans atCount,rfl,trOut,data,keep,
    lmatch.input.trans (gi.trans (mi.trans (kmatch.input.trans di))),lmatch.output.trans (go.trans (mo.trans (kmatch.output.trans doo))),
    ?_,p123.1,fun i hi=>⟨coins123 i hi,by simpa using p123.2 i hi⟩⟩
  intro i outside nr other arena scratch h1 h2 h3 h4
  exact (BitVec.eq_of_toNat_eq (keep i outside h1 h2 h3 h4)).trans ((mframe i outside other arena scratch).trans
    (BitVec.eq_of_toNat_eq ((kmatch.mem i outside).trans (frame0 i nr))))
