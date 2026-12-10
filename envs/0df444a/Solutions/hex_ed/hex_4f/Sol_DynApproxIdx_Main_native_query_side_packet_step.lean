-- Prove2me | solution 1 for DynApproxIdx.Main.native_query_side_packet_step
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:35:27.405342+00:00
-- url     : https://prove2.me/submissions/27d90439-628e-4dfa-b294-7cf44bf4d632

import Definitions.hex_f5.hex_0a.Def_DynApproxIdx_Main_NativeReadSideBatchStep
import Theorems.hex_24.hex_c2.Thm_DynApproxIdx_Main_native_read_query_side_packet_guard
import Theorems.hex_51.hex_82.Thm_DynApproxIdx_Main_native_materialize_query_partition_bit
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeMaterializedQuerySide NativeReadSideBatch
open RangeTree.RAM.Expr (reg)
open NativeLazyParseSide (cell)
set_option maxHeartbeats 3200000
set_option maxRecDepth 11000
private theorem keep (s : NatState) (r v i : ℕ) (ne : i≠r) : (s.put r v).mem i=s.mem i := by simp [NatState.put,Function.update_of_ne ne]
private def V (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) := e.small R s.mem ∧ e.eval s.mem=x
private theorem litV {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : V R s (.lit x) x := ⟨bound,rfl⟩
private theorem regV {R : ℕ} (s : NatState) (r x : ℕ) (lo : r<64) (bound : x<R) (eq : s.mem r=x) : V R s (reg r) x := ⟨⟨Or.inl lo,eq.trans_lt bound⟩,eq⟩
private theorem plusV {R x y : ℕ} {s : NatState} {a b : Expr} (l : V R s a x) (r : V R s b y) : V R s (a+b) (x+y) :=
  ⟨⟨l.1,r.1⟩,congrArg₂ Nat.add l.2 r.2⟩
private theorem loadV {R j x : ℕ} {s : NatState} {e : Expr} (addr : V R s e j) (high : 128 ≤ j) (bound : x<R) (eq : s.mem j=x) : V R s (.load e) x := by
  have v : s.mem (e.eval s.mem)=x := addr.2 ▸ eq
  exact ⟨⟨addr.1,Or.inr (addr.2 ▸ high),v.trans_lt bound⟩,v⟩
private theorem setV {R r x : ℕ} {s : NatState} {e : Expr} (v : V R s e x) : BEval R (.set r e) s 1 (s.put r x) := by obtain ⟨fit,rfl⟩:=v;exact .set fit
private theorem blen (code : Block) (pc : ℕ) : (code.code pc).length=code.size := by
  induction code generalizing pc <;> simp [Block.code, Block.size, *] <;> omega
private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem rightAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem splitTime {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (c : Config w) (n m : ℕ) :
    run P ω c (n+m)=run P ω (run P ω c n) m := by
  rw [Nat.add_comm n m,run,Function.iterate_add_apply];rfl
private theorem roomRoute : route.room := by norm_num [route,flag,choosePair,appendPair,Cmd.room,Expr.need]
private theorem roomClear : clear.room := by norm_num [clear,pop,Cmd.room,Expr.need] <;> decide
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
private theorem stepOn {w : ℕ} (P : Program) (ω : ℕ→BitVec w) (s : Config w) (n : ℕ) :
    run P ω s (n+1)=step P ω (run P ω s n) := Function.iterate_succ_apply' ..
theorem solution : NativeReadSideBatch.StepSpec := by
  intro σ w N base cursor limit id top pc dst p perm temp P ω c pos wide sw aw rb lay idN topB topFit dstLo
    dstHi beforeLimit below sign atCode entry r40 r41 r42 r43 r57 r58 r59 r60 data cp ct
  let a:=perm id
  let t:=temp id
  let prior:=a.or t
  let val:=NativeLazyParseSide.chosen prior (ω c.coinPos)
  let added:=extra p id a.isSome t.isSome
  have saved := lay
  obtain ⟨ta,ps,pf,qs,qf,baseFit⟩:=saved
  have blocks : At P pc (guardCode pc ++ (NativeMaterializedQuerySide.code (oneAt pc) ++ (advance.emit.code (afterLookup pc) ++ [.jmp pc]))) := by
    simpa [NativeReadSideBatch.code,List.append_assoc] using atCode
  have g : At P pc (guardCode pc) := leftAt blocks
  have afterGuard := rightAt blocks
  change At P (oneAt pc) _ at afterGuard
  have afterMaterial := rightAt (A:=NativeMaterializedQuerySide.code (oneAt pc)) (B:=advance.emit.code (afterLookup pc) ++ [.jmp pc]) afterGuard
  have materialLen : (NativeMaterializedQuerySide.code (oneAt pc)).length=TemporarySideJournal.route.emit.size+12+save.emit.size := by
    rw [NativeMaterializedQuerySide.code,List.length_append,blen,lookupCode,List.length_append,blen]
    rfl
  rw [materialLen] at afterMaterial
  change At P (afterLookup pc) _ at afterMaterial
  have atTail:=rightAt (A:=advance.emit.code (afterLookup pc)) (B:=[.jmp pc]) afterMaterial
  rw [blen] at atTail
  have hopInstruction : P[afterAdvance pc]?=some (.jmp pc) := by simpa [afterAdvance] using atTail 0 (by simp)
  let s:=run P ω c 3
  have live : cursor<limit := by omega
  have ⟨⟨point,name,headKeep,si,so,sc⟩,sAlive,sPeak⟩:=native_read_query_side_packet_guard w pc cursor limit P ω c (by omega) (by omega) sign g entry r57 r58
  rw [if_pos live] at point
  have keepNat (i : ℕ) (h:i∉guardRegs) := congrArg BitVec.toNat (headKeep i h)
  have oldCache (S F : ℕ) (lo1:128 ≤ S) (lo2:128 ≤ F) (z : NativeLazyParseSide.Cache)
      (h : NativeLazyParseSide.cached c.mem S F N z) : NativeLazyParseSide.cached s.mem S F N z := by
    intro i hi
    exact copyCell _ (headKeep _ (by simp [guardRegs];omega)) (headKeep _ (by simp [guardRegs];omega)) (h i hi)
  obtain ⟨k,kt,hpc,answer,coins,cPersist,cTemp,jTop,jLog,ui,uo,hFrame,lFrame,active,peak⟩:=
    native_materialize_query_partition_bit σ w N base id top (oneAt pc) dst p perm temp P ω s pos wide sw rb lay idN topB topFit dstLo (by omega)
    (leftAt afterGuard) point
    ⟨(keepNat 40 (by decide)).trans r40,(keepNat 41 (by decide)).trans r41,(keepNat 42 (by decide)).trans r42,
      (keepNat 43 (by decide)).trans r43,(congrArg BitVec.toNat (name live)).trans data,(keepNat 60 (by decide)).trans r60⟩
    ((keepNat 59 (by decide)).trans r59) (oldCache _ _ ta (by have :=lay.pside;omega) _ cp)
    (oldCache _ _ (by have :=lay.pside;have :=lay.pflag;omega)
      (by have :=lay.pside;have :=lay.pflag;have :=lay.qside;omega) _ ct)
  change s.coinPos=c.coinPos at sc
  rw [sc] at answer coins cTemp
  let u:=run P ω s k
  let v:=observe u
  let z:=v.put 57 (cursor+3)
  have uv : v.mem 57=cursor :=
    (congrArg BitVec.toNat (lFrame 57 (by decide) (by decide))).trans ((keepNat 57 (by decide)).trans r57)
  have small : cursor<cap σ := by omega
  have tr : BEval (cap σ) advance v 1 z :=
    setV (plusV (regV v 57 cursor (by decide) small uv) (litV v 3 (by omega)))
  have afterPoint : u.pc=afterLookup pc := hpc
  obtain ⟨m,mt,zpc,link,zAlive,zPeak⟩:=
    native_command_link advance (by simp [advance,Cmd.room,Expr.need]) σ w aw v z 1 tr P ω (afterLookup pc) u afterPoint (leftAt afterMaterial) ⟨fun _ _=>rfl,rfl,rfl⟩
  let e:=run P ω u m
  let d:Config w:={e with pc:=pc}
  have jmp : step P ω e=d := by simp [step,show e.pc=afterAdvance pc from zpc,hopInstruction,d]
  have reaches : run P ω c (3+k+m+1)=d := by
    rw [stepOn,splitTime P ω c (3+k) m,splitTime P ω c 3 k];exact jmp
  have jAlive : ¬ IsCompleted P e := by simp [IsCompleted,show e.pc=afterAdvance pc from zpc,hopInstruction]
  have dmem (i : ℕ) (outside : Outside 64 i) : (d.mem i).toNat=z.mem i := link.mem i outside
  have final (i : ℕ) (outside : Outside 64 i) (other:i≠57) : d.mem i=u.mem i := by
    apply BitVec.eq_of_toNat_eq
    exact (dmem _ outside).trans (keep _ _ _ _ other)
  have keepCache (S F : ℕ) (ls:128 ≤ S) (lf:128 ≤ F) (state : NativeLazyParseSide.Cache)
      (ok : NativeLazyParseSide.cached u.mem S F N state) : NativeLazyParseSide.cached d.mem S F N state := by
    intro i hi
    exact copyCell _ (final _ (.inr (by omega)) (by omega)) (final _ (.inr (by omega)) (by omega)) (ok i hi)
  have reg (j : ℕ) (low:j<64) (other:j∉changedRegs) : d.mem j=c.mem j := by
    obtain ⟨⟨g,l⟩,g57⟩:=Finset.notMem_union.mp other |>.imp_left Finset.notMem_union.mp
    have ne:j≠57:=by simpa using g57
    exact (final j (.inl low) ne).trans ((lFrame j low l).trans (headKeep j g))
  refine ⟨3+k+m+1,?_,?_⟩
  · unfold charge;omega
  dsimp only
  rw [reaches]
  refine ⟨rfl,(dmem 57 (.inl (by decide))).trans (by simp [z,NatState.put]),
    (final _ (.inr (by omega)) (by omega)).trans answer,(zPeak m le_rfl).1.trans coins,
    keepCache _ _ ta (by have :=lay.pside;omega) _ cPersist,keepCache _ _ (by have :=lay.pside;have :=lay.pflag;omega)
      (by have :=lay.pside;have :=lay.pflag;have :=lay.qside;omega) _ cTemp,
    (congrArg BitVec.toNat (final 60 (.inl (by decide)) (by decide))).trans jTop,
    ?_,link.input.trans (ui.trans si),link.output.trans (uo.trans so),?_,reg,?_,?_⟩
  · intro j hj
    exact (congrArg BitVec.toNat (final (top+j) (.inr (by omega)) (by omega))).trans (jLog j hj)
  · intro j low ne range notAdded
    exact (final j (.inr low) (by omega)).trans ((hFrame j low ne range notAdded).trans (headKeep _ (by simp [guardRegs];omega)))
  · intro j hj
    by_cases small : j<3
    · exact sAlive _ small
    by_cases mid : j<3+k
    · have eq : run P ω c j=run P ω s (j-3) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [eq];exact active _ (by omega)
    by_cases late : j<3+k+m
    · have eq : run P ω c j=run P ω u (j-(3+k)) := by
        dsimp [u,s];rw [←splitTime,←splitTime,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
      rw [eq];exact (zAlive _ (by omega)).2.2
    have eq : j=3+k+m := by omega
    rw [eq,splitTime P ω c (3+k) m,splitTime P ω c 3 k];exact jAlive
  · intro j hj
    have a1 : usedCells s ≤ usedCells c+3 := sPeak 3 le_rfl
    have afterP (n : ℕ) (h:n ≤ k) : usedCells (run P ω s n) ≤ usedCells c+↑(3+k)+7 := by
      calc
        _ ≤ usedCells s+↑k+7 := peak _ h
        _ ≤ (usedCells c+3)+↑k+7 := add_le_add (add_le_add a1 le_rfl) le_rfl
        _ = _ := by push_cast;abel
    have afterW (n : ℕ) (h:n ≤ m) : usedCells (run P ω u n) ≤ usedCells c+↑(3+k+m)+7 := by
      have lift : (↑n:ℕ∞) ≤ ↑m := by exact_mod_cast h
      calc
        _ ≤ usedCells u+↑n := (zPeak _ h).2
        _ ≤ (usedCells c+↑(3+k)+7)+↑m := add_le_add (afterP k le_rfl) lift
        _ = _ := by push_cast;abel
    have enlarge (n : ℕ) (fit:n ≤ 3+k+m+1) : usedCells c+↑n+7 ≤ usedCells c+↑(3+k+m+1)+7 := by
      have hc : (↑n:ℕ∞) ≤ ↑(3+k+m+1) := by exact_mod_cast fit
      exact add_le_add (add_le_add le_rfl hc) le_rfl
    by_cases small : j ≤ 3
    · exact (sPeak j small).trans ((le_self_add : usedCells c+↑j ≤ usedCells c+↑j+7).trans (enlarge _ hj))
    by_cases mid : j ≤ 3+k
    · have eq : run P ω c j=run P ω s (j-3) := by rw [←splitTime,Nat.add_sub_of_le (by omega)]
      rw [eq];exact (afterP _ (by omega)).trans (enlarge _ (by omega))
    by_cases late : j ≤ 3+k+m
    · have eq : run P ω c j=run P ω u (j-(3+k)) := by
        dsimp [u,s];rw [←splitTime,←splitTime,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
      rw [eq];exact (afterW _ (by omega)).trans (enlarge _ (by omega))
    have eq : j=3+k+m+1 := by omega
    rw [eq,reaches]
    exact (afterW m le_rfl).trans (enlarge _ (by omega))
