-- Prove2me | solution 1 for DynApproxIdx.Main.native_singleton_row_write
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:56:52.495708+00:00
-- url     : https://prove2.me/submissions/f8ace093-0744-4a86-93b7-d3d1bde5b538

import Definitions.hex_62.hex_29.Def_DynApproxIdx_Main_NativeSingletonRowWrite

open DynApproxIdx.Main NativeSingletonVocabulary NativeSingletonRowWrite
open RangeTree.RAM FixedScaleController
open NativeNumericFormation (wordsAt)
open RangeTree.RAM.Expr (reg)

set_option maxHeartbeats 1600000

private def valAt (s : NatState) (x : Source) := x.value s.mem
private def regBound : Source → Prop
  | .constant _ => True
  | .register i => i < 64

private theorem runFields (R r j p : ℕ) (xs : List Source) (s : NatState)
    (low : r < 64) (dest : s.mem r = p) (hi : 128 ≤ p)
    (fits : p+j+xs.length < R)
    (src : ∀ x ∈ xs, regBound x ∧ valAt s x < R) :
    ∃ d, BEval R (fields r j xs) s xs.length d ∧ d.input=s.input ∧ d.output=s.output ∧
      wordsAt d.mem (p+j) (xs.map (valAt s)) ∧
      ∀ i, i<p+j ∨ p+j+xs.length ≤ i → d.mem i=s.mem i := by
  induction xs generalizing s j with
  | nil => exact ⟨s,.skip s,rfl,rfl,by simp [wordsAt],fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨hx,hv⟩ := src x List.mem_cons_self
    simp only [List.length_cons] at fits
    let u := s.put (p+j) (valAt s x)
    have step : BEval R (.store (reg r+Expr.lit j) x.expr) s 1 u := by
      have lt : j < R := by omega
      have e : (reg r+Expr.lit j).eval s.mem = p+j := by simp [Expr.eval,Op.nat,dest]
      have v : x.expr.eval s.mem = valAt s x := by cases x <;> rfl
      have ok : x.expr.small R s.mem := by
        cases x with
        | constant n => exact hv
        | register i => exact ⟨Or.inl hx,hv⟩
      change BEval _ _ _ _ (s.put _ _)
      rw [←v,←e]
      exact Executes.store ⟨⟨Or.inl low,by omega⟩,lt⟩ (Or.inr (by rw [e];omega)) ok
    have stays (i : ℕ) (h : i ≠ p+j) : u.mem i = s.mem i := by
      simp [u,NatState.put,Function.update_of_ne h]
    have held (y : Source) (h : y ∈ xs) : valAt u y = valAt s y := by
      have a := (src y (List.mem_cons_of_mem _ h)).1
      cases y with
      | constant n => rfl
      | register i => exact stays i (by change i < 64 at a;omega)
    obtain ⟨d,hd,inp,out,w,f⟩ := ih (j+1) u ((stays r (by omega)).trans dest) (by omega)
      (fun y h => by rw [held y h];exact src y (List.mem_cons_of_mem _ h))
    rw [List.map_congr_left held] at w
    refine ⟨d,?_,inp,out,?_,?_⟩
    · simpa only [fields,List.length_cons,Nat.add_comm 1] using Executes.seq step hd
    · intro i lt
      rw [List.map_cons] at lt ⊢
      cases i with
      | zero =>
        rw [Nat.add_zero,f _ (Or.inl (by omega))]
        simp [u,NatState.put]
      | succ i =>
        rw [show p+j+(i+1) = p+(j+1)+i by omega]
        exact w i (by simpa using lt)
    · intro i h
      rw [List.length_cons] at h
      exact (f i (by omega)).trans (stays i (by omega))

private theorem runSet {R i v : ℕ} {e : Expr} {s : NatState} (ok : e.small R s.mem)
    (eq : e.eval s.mem = v) : BEval R (.set i e) s 1 (s.put i v) := by
  rw [←eq]; exact .set ok

private theorem runSide {R : ℕ} {s : NatState} {r : PassRow} {id : ℕ} {bit : Bool}
    (big : 3 < R) (idfit : id < R) (sidefit : r.side < R)
    (hs : s.mem 6 = r.side) (hi : s.mem 2 = id) (ready : Ready r id bit s.mem) :
    BEval R readSide s 2 (s.put 6 bit.toNat) := by
  have ok : (reg 6).small R s.mem := ⟨Or.inl (by decide),hs ▸ sidefit⟩
  by_cases h : 0 < r.side
  · have ⟨lower,v⟩ := ready.2 h
    have e : (reg 6+reg 2).eval s.mem = r.side+id := by simp [Expr.eval,Op.nat,hs,hi]
    refine Executes.yes ⟨by change 0<R;omega,ok⟩ (by change 0<s.mem 6;omega) (runSet ?_ ?_)
    · refine ⟨⟨ok,Or.inl (by decide),hi ▸ idfit⟩,Or.inr (by rw [e];omega),?_⟩
      rw [e,v]; cases bit <;> simp <;> omega
    · exact congrArg s.mem e |>.trans v
  · rw [ready.1 (by omega)]
    exact Executes.no ⟨by change 0<R;omega,ok⟩ (by change s.mem 6 ≤ 0;omega)
      (runSet (by change 0<R;omega) rfl)

private theorem regAt (s : NatState) (R i x : ℕ) (lo : i < 64) (lt : x < R)
    (value : s.mem i = x) : (reg i).small R s.mem := ⟨Or.inl lo,value ▸ lt⟩

private theorem loadAt {R i v : ℕ} {e : Expr} {s : NatState} (ok : e.small R s.mem)
    (eq : e.eval s.mem = i) (lo : 128 ≤ i) (fit : v < R) (value : s.mem i = v) :
    (Expr.load e).small R s.mem ∧ (Expr.load e).eval s.mem = v := by
  refine ⟨⟨ok,Or.inr (by omega),?_⟩,?_⟩
  · rw [eq,value];exact fit
  · change s.mem _ = v
    rw [eq,value]

private theorem records {R addr p q id : ℕ} {bit : Bool} (s : NatState)
    (low : 160 ≤ addr) (early : addr+5 ≤ p) (late : p+13 ≤ q)
    (fits : q+19 < R) (idfit : id+1 < R) (jfit : s.mem 0 < R)
    (r1 : s.mem 1 = addr) (r2 : s.mem 2 = id) (r3 : s.mem 3 = id+1)
    (r4 : s.mem 4 = p) (r5 : s.mem 5 = q) (r6 : s.mem 6 = bit.toNat)
    (r7 : s.mem 7 = bit.toNat+1) :
    ∃ d, BEval R (cmds [fields 4 0 sourceFields, fields 5 0 viewFields,
         fields 1 0 rowFields,.set 0 (reg 0+1)]) s 35 d ∧
      d.mem 0 = s.mem 0+1 ∧ d.input=s.input ∧ d.output=s.output ∧
      wordsAt d.mem addr [p,1] ∧ wordsAt d.mem p (sourceWords id bit) ∧
      wordsAt d.mem q (viewWords id bit) ∧
      ∀ i, 128 ≤ i → (i<addr ∨ addr+2 ≤ i) →
        (i<p ∨ p+13 ≤ i) → (i<q ∨ q+19 ≤ i) → d.mem i=s.mem i := by
  have b : bit.toNat ≤ 1 := by cases bit <;> decide
  obtain ⟨u,uh,ui,uo,us,fu⟩ := runFields R 4 0 p sourceFields s (by decide) r4 (by omega)
    (by change p+0+13 < R;omega) (by
      intro x hx
      simp only [sourceFields,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [regBound,valAt,Source.value] <;> omega)
  change ∀ i, i<p ∨ p+13 ≤ i → u.mem i=s.mem i at fu
  rw [show sourceFields.map (valAt s) = sourceWords id bit by
    simp [sourceFields,valAt,Source.value,r2,r7,sourceWords]] at us
  have u3 := (fu 3 (by omega)).trans r3
  have u6 := (fu 6 (by omega)).trans r6
  obtain ⟨v,vh,vi,vo,vs,fv⟩ := runFields R 5 0 q viewFields u (by decide)
    ((fu 5 (by omega)).trans r5) (by omega) (by change q+0+19 < R;omega) (by
      intro x hx
      simp only [viewFields,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [regBound,valAt,Source.value] <;> omega)
  change ∀ i, i<q ∨ q+19 ≤ i → v.mem i=u.mem i at fv
  rw [show viewFields.map (valAt u) = viewWords id bit by
    simp [viewFields,valAt,Source.value,u3,u6,viewWords]] at vs
  have v4 := (fv 4 (by omega)).trans ((fu 4 (by omega)).trans r4)
  obtain ⟨z,zh,zi,zo,zs,fz⟩ := runFields R 1 0 addr rowFields v (by decide)
    ((fv 1 (by omega)).trans ((fu 1 (by omega)).trans r1)) (by omega)
    (by change addr+0+2 < R;omega) (by
      intro x hx
      simp only [rowFields,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp [regBound,valAt,Source.value] <;> omega)
  change ∀ i, i<addr ∨ addr+2 ≤ i → z.mem i=v.mem i at fz
  rw [show rowFields.map (valAt v) = [p,1] by
    simp [rowFields,valAt,Source.value,v4]] at zs
  have z0 := (fz 0 (by omega)).trans ((fv 0 (by omega)).trans (fu 0 (by omega)))
  let d := z.put 0 (s.mem 0+1)
  have last : BEval R (.set 0 (reg 0+1)) z 1 d :=
    runSet ⟨regAt _ _ _ _ (by decide) (by omega) z0,by change 1<R;omega⟩
      (by simp [Expr.eval,Op.nat,z0])
  have fd (i : ℕ) (lo : 128 ≤ i) : d.mem i=z.mem i := by
    simp [d,NatState.put,Function.update_of_ne (show i ≠ 0 by omega)]
  refine ⟨d,.seq uh (.seq vh (.seq zh (.seq last (.skip d)))),by simp [d,NatState.put],
    zi.trans (vi.trans ui),zo.trans (vo.trans uo),?_,?_,?_,?_⟩
  · intro i h
    rw [fd _ (by omega)]
    exact zs i h
  · intro i h
    change i<13 at h
    rw [fd _ (by omega),fz _ (by omega),fv _ (by omega)]
    exact us i h
  · intro i h
    rw [fd _ (by omega),fz _ (by omega)]
    exact vs i h
  · intro i lo ad sp cp
    rw [fd _ lo,fz _ ad,fv _ cp,fu _ sp]

theorem solution : NativeSingletonRowWrite.Spec := by
  refine ⟨?_,?_⟩
  · norm_num [body,cmds,readSide,fields,rowFields,viewFields,sourceFields,Source.expr,
      Cmd.room,Expr.need]
    decide
  intro R start j r bit s p q dir sep fits sidefit sj st sr ready
  let addr := rowAddress directory j
  change addr+5 ≤ start at dir
  have addrInfo : addr = 160+5*j := rfl
  have labelInfo : label j = (j+1)/2 := rfl
  have pInfo : p = start+13*j := rfl
  have qInfo : q = r.companion+32*p := rfl
  have s4 : s.mem (addr+4) = r.companion := sr 4
  have s3 : s.mem (addr+3) = r.side := sr 3
  have big : 160 < R := by omega
  let z1 := s.put 1 addr
  let z2 := z1.put 2 (label j)
  let z3 := z2.put 3 (label j+1)
  let z4 := z3.put 4 p
  let z5 := z4.put 5 q
  let z6 := z5.put 6 r.side
  let z7 := z6.put 6 bit.toNat
  let z8 := z7.put 7 (bit.toNat+1)
  have f3 (i : ℕ) (h : 128 ≤ i) : z3.mem i=s.mem i := by
    simp [z3,z2,z1,NatState.put,Function.update_of_ne (show i ≠ 3 by omega),
      Function.update_of_ne (show i ≠ 2 by omega),Function.update_of_ne (show i ≠ 1 by omega)]
  have f4 (i : ℕ) (h : 128 ≤ i) : z4.mem i=s.mem i := by
    simpa [z4,NatState.put,Function.update_of_ne (show i ≠ 4 by omega)] using f3 i h
  have f5 (i : ℕ) (h : 128 ≤ i) : z5.mem i=s.mem i := by
    simpa [z5,NatState.put,Function.update_of_ne (show i ≠ 5 by omega)] using f4 i h
  have f6 (i : ℕ) (h : 128 ≤ i) : z6.mem i=s.mem i := by
    simpa [z6,NatState.put,Function.update_of_ne (show i ≠ 6 by omega)] using f5 i h
  have f8 (i : ℕ) (h : 128 ≤ i) : z8.mem i=s.mem i := by
    simpa [z8,z7,z6,NatState.put,Function.update_of_ne (show i ≠ 7 by omega),
      Function.update_of_ne (show i ≠ 6 by omega)] using f5 i h
  have h1 : BEval R (.set 1 (160+5*reg 0)) s 1 z1 :=
    runSet ⟨big,by change 5 < R;omega,regAt _ _ _ _ (by decide) (by omega) sj⟩
      (by simp [Expr.eval,Op.nat,sj,addrInfo])
  have z10 : z1.mem 0=j := by simp [z1,NatState.put,sj]
  have h2 : BEval R (.set 2 ((reg 0+1)/2)) z1 1 z2 :=
    runSet ⟨⟨regAt _ _ _ _ (by decide) (by omega) z10,by change 1<R;omega⟩,by change 2<R;omega⟩
      (by change (z1.mem 0+1)/2 = (j+1)/2;rw [z10])
  have z22 : z2.mem 2=label j := by simp [z2,NatState.put]
  have h3 : BEval R (.set 3 (reg 2+1)) z2 1 z3 :=
    runSet ⟨regAt _ _ _ _ (by decide) (by omega) z22,by change 1<R;omega⟩
      (by simp [Expr.eval,Op.nat,z22])
  have z30 : z3.mem 0=j := by simp [z3,z2,NatState.put,z10]
  have startLoad := loadAt (s:=z3) (e:=.lit (header+8)) (R:=R)
    (by change 136<R;omega) rfl (by change 128 ≤ 136;decide)
    (by omega) ((f3 (header+8) (by decide)).trans st)
  have h4 : BEval R (.set 4 (.load (.lit (header+8))+13*reg 0)) z3 1 z4 :=
    runSet ⟨startLoad.1,by change 13<R;omega,regAt _ _ _ _ (by decide) (by omega) z30⟩
      (by change (Expr.load _).eval _ + 13*z3.mem 0 = p; rw [startLoad.2,z30,pInfo])
  have z41 : z4.mem 1=addr := by simp [z4,z3,z2,z1,NatState.put]
  have z44 : z4.mem 4=p := by simp [z4,NatState.put]
  have cpLoad := loadAt (s:=z4) (e:=reg 1+4) (R:=R)
    ⟨regAt _ _ _ _ (by decide) (by omega) z41,by change 4<R;omega⟩
    (by simp [Expr.eval,Op.nat,z41]) (by omega) (by omega) ((f4 _ (by omega)).trans s4)
  have h5 : BEval R (.set 5 (.load (reg 1+4)+32*reg 4)) z4 1 z5 :=
    runSet ⟨cpLoad.1,by change 32<R;omega,regAt _ _ _ _ (by decide) (by omega) z44⟩
      (by change (Expr.load _).eval _ + 32*z4.mem 4 = q;rw [cpLoad.2,z44,qInfo])
  have z51 : z5.mem 1=addr := by simp [z5,NatState.put,z41]
  have sideLoad := loadAt (s:=z5) (e:=reg 1+3) (R:=R)
    ⟨regAt _ _ _ _ (by decide) (by omega) z51,by change 3<R;omega⟩
    (by simp [Expr.eval,Op.nat,z51]) (by omega) sidefit ((f5 _ (by omega)).trans s3)
  have h6 : BEval R (.set 6 (.load (reg 1+3))) z5 1 z6 := runSet sideLoad.1 sideLoad.2
  have z62 : z6.mem 2=label j := by simp [z6,z5,z4,z3,NatState.put,z22]
  have h7 : BEval R readSide z6 2 z7 :=
    runSide (by omega) (by omega) sidefit (by simp [z6,NatState.put]) z62
      ⟨ready.1,fun h => ⟨(ready.2 h).1,(f6 _ (by have := (ready.2 h).1;omega)).trans (ready.2 h).2⟩⟩
  have z76 : z7.mem 6=bit.toNat := by simp [z7,NatState.put]
  have bb : bit.toNat ≤ 1 := by cases bit <;> decide
  have h8 : BEval R (.set 7 (reg 6+1)) z7 1 z8 :=
    runSet ⟨regAt _ _ _ _ (by decide) (by omega) z76,by change 1<R;omega⟩
      (by simp [Expr.eval,Op.nat,z76])
  have z80 : z8.mem 0=j := by simp [z8,z7,z6,z5,z4,NatState.put,z30]
  obtain ⟨d,hd,d0,di,do',dw,ds,dv,df⟩ := records (addr:=addr) (bit:=bit) (id:=label j)
    z8 (by omega) (by omega) sep fits (by omega) (by omega)
    (by simp [z8,z7,z6,NatState.put,z51]) (by simp [z8,z7,NatState.put,z62])
    (by simp [z8,z7,z6,z5,z4,z3,NatState.put]) (by simp [z8,z7,z6,z5,NatState.put,z44])
    (by simp [z8,z7,z6,z5,NatState.put]) (by simp [z8,NatState.put,z76]) (by simp [z8,NatState.put])
  refine ⟨d,.seq h1 (.seq h2 (.seq h3 (.seq h4 (.seq h5 (.seq h6 (.seq h7 (.seq h8 hd))))))),
    d0.trans (by rw [z80]),di,do',⟨?_,ds,dv⟩,fun i h a b c => (df i h a b c).trans (f8 i h)⟩
  intro i
  fin_cases i
  · exact dw 0 (by simp)
  · exact dw 1 (by simp)
  · exact ((df (addr+2) (by omega) (by omega) (by omega) (by omega)).trans
      (f8 _ (by omega))).trans (sr 2)
  · exact ((df (addr+3) (by omega) (by omega) (by omega) (by omega)).trans
      (f8 _ (by omega))).trans (sr 3)
  · exact ((df (addr+4) (by omega) (by omega) (by omega) (by omega)).trans
      (f8 _ (by omega))).trans (sr 4)

