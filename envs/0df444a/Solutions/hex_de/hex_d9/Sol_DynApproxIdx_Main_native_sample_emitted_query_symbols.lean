-- Prove2me | solution 1 for DynApproxIdx.Main.native_sample_emitted_query_symbols
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:03:07.527865+00:00
-- url     : https://prove2.me/submissions/f20cf2d6-9ccb-49ca-96b4-c5acfa7e6eb5

import Definitions.hex_b7.hex_8e.Def_DynApproxIdx_Main_NativeEmittedQuerySides
import Theorems.hex_76.hex_46.Thm_DynApproxIdx_Main_native_pack_emitted_side_requests
import Theorems.hex_40.hex_a1.Thm_DynApproxIdx_Main_native_materialize_all_query_partition_bits
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
open DynBrooks DynApproxIdx.Main RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides NativeReadSideBatch NativePermanentSidePackets
open RangeTree.RAM.Expr (reg)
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
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;>simpa [cell,side,flag] using h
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

private theorem putEq (s : NatState) (r v i : ℕ) (neq : i≠r) : (s.put r v).mem i=s.mem i := by
  simp [NatState.put,Function.update_of_ne neq]

private theorem observed {w : ℕ} (s : Config w) : Matches (observe s) (view s) := by
  refine ⟨?_,rfl,rfl⟩
  intro i hi;rfl

private theorem packLift {w : ℕ} (c : Config w) (p : ℕ) (ids : List ℕ) (m : NativeEmittedSidePackets.AtIds (observe c).mem p ids) : packAt c.mem p ids := by
  induction ids generalizing p with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,?_⟩
    · have h:=m 0 (by simp)
      change (c.mem (p+3*0)).toNat=(x::xs)[0]! at h
      simpa using h
    ·
      apply ih (p+3)
      intro i hi
      have h := m (i+1) (by simp;omega)
      simpa only [show p+3*(i+1)=p+3+3*i by omega,List.getElem!_cons_succ] using h

theorem solution : NativeEmittedQuerySides.Spec := by
  intro σ w N base src cursor work top pc ids p perm cache P ω c ready here entry trace
  let lim:=cursor+3*ids.length
  let s:=observe c
  obtain ⟨w0,width0,width1,width2,width3,baseFit,layout,idFit,baseTop,topFit,workLo,span,layoutEnd,physFit,srcLo,curLo,srcFit,curFit,
    area,r30,r29,r35,inRows,r40,r41,r42,r43,r57,r59,r60,empty,known⟩:=ready
  have idsFit (i : ℕ) (hi:i∈ids) : i<cap σ := by
    have lo:=idFit i hi
    have a:=layout.pside
    have b:=layout.pflag
    have h:=layout.qside
    have j:=layout.qflag
    have x:=layout.limit
    omega
  obtain ⟨u,tr,x30,x35,image,ui,uo,frame⟩:=native_pack_emitted_side_requests.1 (cap σ) src cursor ids s srcLo curLo srcFit curFit area idsFit r30 r29 r35 inRows
  let v:=u.put 58 lim
  have last : BEval (cap σ) setLimit u 1 v := by
    change BEval _ (.set 58 (reg 35)) _ _ (u.put 58 lim)
    change u.mem 35=lim at x35
    rw [←x35];exact .set ⟨.inl (by decide),x35.trans_lt curFit⟩
  have prep : BEval (cap σ) prepare s (5*ids.length+2) v := by
    rw [show 5*ids.length+2=(5*ids.length+1)+1 by omega]
    exact .seq tr last
  have room : prepare.room := ⟨native_pack_emitted_side_requests.2,by dsimp [setLimit,Cmd.room,Expr.need];decide⟩
  obtain ⟨k,kt,pc1,link,inside,peaks⟩:=native_command_link _ room σ w width0 s v _ prep P ω pc c entry (leftAt here) (observed c)
  let d:=run P ω c k
  have addr (i : ℕ) (a:128 ≤ i) (rg:i<cursor ∨ lim ≤ i) : d.mem i=c.mem i :=
    BitVec.eq_of_toNat_eq ((link.mem i (.inr a)).trans ((putEq _ _ _ _ (by omega)).trans (frame i (by simp [NativeEmittedSidePackets.changed];omega) rg)))
  have regs (i : ℕ) (tiny:i<64) (nr:i∉NativeEmittedSidePackets.changed) (neq:i≠58) : (d.mem i).toNat=s.mem i :=
    (link.mem i (.inl tiny)).trans ((putEq _ _ _ _ neq).trans (frame i nr (.inl (by omega))))
  have setup : Setup p work cursor lim top d :=
    ⟨(regs 40 (by decide) (by decide) (by decide)).trans r40,(regs 41 (by decide) (by decide) (by decide)).trans r41,
      (regs 42 (by decide) (by decide) (by decide)).trans r42,(regs 43 (by decide) (by decide) (by decide)).trans r43,
      (regs 57 (by decide) (by decide) (by decide)).trans r57,(link.mem 58 (.inl (by decide))).trans (by simp [v,NatState.put]),
      (regs 59 (by decide) (by decide) (by decide)).trans r59,(regs 60 (by decide) (by decide) (by decide)).trans r60⟩
  have packs : packAt d.mem cursor ids := by
    apply packLift d cursor ids
    intro j hj
    exact (link.mem _ (.inr (by omega))).trans ((putEq _ _ _ _ (by omega)).trans (image j hj))
  have pt := layout.floor
  have ps := layout.pside
  have pf := layout.pflag
  have qs := layout.qside
  have together (a b : ℕ) (ah:lim≤a) (bh:lim≤b) (l:128≤a) (r:128≤b) (cache : Cache) (old:cached c.mem a b N cache) : cached d.mem a b N cache := by
    intro i hi
    exact copyCell (cache i) (addr _ (by omega) (.inr (by omega))) (addr _ (by omega) (.inr (by omega))) (old i hi)
  have readCode := afterAt (A:=prepare.emit.code pc) (B:=NativeReadSideBatch.code (scanAt pc)) here
  rw [blen] at readCode
  have ep : cached d.mem p.persistentSide p.persistentFlag N perm := together _ _ (by omega) (by omega) (by omega) (by omega) _ empty
  have qp : cached d.mem p.querySide p.queryFlag N cache := together _ _ (by omega) (by omega) (by omega) (by omega) _ known
  have sameCoin : d.coinPos=c.coinPos := (peaks k le_rfl).1
  obtain ⟨m,mt,post,alive,peak⟩:=native_materialize_all_query_partition_bits σ w N base cursor lim top (scanAt pc) work ids p perm cache P ω d
    w0 width1 width2 width3 baseFit layout idFit baseTop topFit workLo span rfl layoutEnd physFit readCode pc1 setup packs ep qp
  obtain ⟨finish,setup',coins,emp,cache',log,bits,di,doo,frame',lowFrame⟩:=post
  rw [sameCoin] at setup' coins cache' log bits frame'
  have p1 : Progress P ω c k 0 := ⟨fun i hi=>(inside i hi).2.2,fun i hi=>by
    simpa using (peaks i hi).2.trans (add_le_add le_rfl (by exact_mod_cast hi))⟩
  have p2 : Progress P ω d m (7*ids.length) := ⟨alive,peak⟩
  have prog:=join P ω c k m 0 (7*ids.length) p1 p2
  refine ⟨k+m,by unfold budget;omega,?_⟩
  dsimp only
  rw [splitTime P ω c k m]
  refine ⟨finish,coins,cache',emp,?_,setup'.2.2.2.2.2.2.2,log,di.trans (link.input.trans ui),doo.trans (link.output.trans uo),?_,?_,prog.1,by simpa using prog.2⟩
  · intro j hj
    exact bits j hj
  · exact (lowFrame 63 (by decide) (by decide)).trans (BitVec.eq_of_toNat_eq (regs 63 (by decide) (by decide) (by decide)))
  · intro j hj arr side log miss
    exact (frame' j hj side log miss).trans (addr j hj arr)
