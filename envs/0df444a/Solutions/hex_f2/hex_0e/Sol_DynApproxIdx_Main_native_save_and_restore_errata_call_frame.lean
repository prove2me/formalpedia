-- Prove2me | solution 1 for DynApproxIdx.Main.native_save_and_restore_errata_call_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:36:50.419887+00:00
-- url     : https://prove2.me/submissions/886e2c32-29d4-4eb3-ac27-7fd748dcaa66

import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCallFrame DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

private theorem atAddr {s : NatState} {base : ℕ} (k : ℕ) (ptr : s.mem 63=base) :
    (NativeErrataCallFrame.address k).eval s.mem=base+k := by
  change s.mem 63+k=_
  rw [ptr]

private theorem addrSmall {R base k : ℕ} {s : NatState} (ptr : s.mem 63=base) (fit : base+k < R) :
    (NativeErrataCallFrame.address k).small R s.mem := by
  exact ⟨⟨Or.inl (by decide),ptr.symm ▸ (by omega : base < R)⟩,by change k < R;omega⟩

private theorem saveBlock (R base : ℕ) (regs : List ℕ) (offset : ℕ) (s : NatState)
    (low : 128 ≤ base) (fit : base+offset+regs.length < R) (ptr : s.mem 63=base)
    (v : ∀r∈regs,r < 63 ∧ s.mem r < R) :
    ∃ d,BEval R (save offset regs) s regs.length d ∧
      wordsAt d.mem (base+offset) (regs.map s.mem) ∧ d.mem 63=base ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j < base+offset ∨ base+offset+regs.length ≤ j → d.mem j=s.mem j := by
  induction regs generalizing offset s with
  | nil => exact ⟨s,.skip s,fun _ h=>by simp at h,ptr,rfl,rfl,fun _ _=>rfl⟩
  | cons r rs ih =>
    obtain ⟨rLo,rHi⟩:=v r (by simp)
    rw [List.length_cons] at fit
    let a:=s.put (base+offset) (s.mem r)
    have first : BEval R (.store (NativeErrataCallFrame.address offset) (reg r)) s 1 a := by
      have check:=addrSmall ptr (by omega : base+offset < R)
      have lo : 128 ≤ (NativeErrataCallFrame.address offset).eval s.mem := by rw [atAddr offset ptr];omega
      have direct : BEval R (.store (NativeErrataCallFrame.address offset) (reg r)) s 1
          (s.put ((NativeErrataCallFrame.address offset).eval s.mem) ((reg r).eval s.mem)) :=
        .store check (Or.inr lo) ⟨Or.inl (by omega),rHi⟩
      simpa only [a,atAddr offset ptr,Expr.eval] using direct
    have same (j : ℕ) (h : j≠base+offset) : a.mem j=s.mem j := by
      simp [a,NatState.put,Function.update_of_ne h]
    have held (j : ℕ) (h : j∈rs) := v j (List.mem_cons_of_mem _ h)
    obtain ⟨d,run,stored,baseD,ip,ot,preserve⟩:=ih (offset+1) a (by omega)
      ((same 63 (by omega)).trans ptr) (fun j h=>⟨(held j h).1,(same j (by have := (held j h).1;omega)).symm ▸ (held j h).2⟩)
    refine ⟨d,?_,?_,baseD,ip,ot,?_⟩
    · rw [save,List.length_cons,show rs.length+1=1+rs.length by omega]
      exact .seq first run
    · intro i bound
      cases i with
      | zero =>
        have hit := preserve (base+offset) (Or.inl (by omega))
        simpa [a,NatState.put] using hit
      | succ i =>
        have ib : i < rs.length := by simpa using bound
        have hit := stored i (by simpa using ib)
        have eq : rs.map a.mem=rs.map s.mem := List.map_congr_left (fun j h=>same j (by have := (held j h).1;omega))
        rw [eq] at hit
        simpa only [List.map_cons,List.getElem!_cons_succ,show base+(offset+1)+i=base+offset+(i+1) by omega] using hit
    · intro j out
      rw [List.length_cons] at out
      exact (preserve j (by omega)).trans (same j (by omega))

private theorem restoreBlock (R base : ℕ) (regs vals : List ℕ) (offset : ℕ) (s : NatState)
    (low : 128 ≤ base) (fit : base+offset+regs.length < R) (ptr : s.mem 63=base) (len : vals.length=regs.length)
    (nd : regs.Nodup) (small : ∀r∈regs,r < 63) (values : ∀v∈vals,v < R) (stored : wordsAt s.mem (base+offset) vals) :
    ∃ d,BEval R (restore offset regs) s regs.length d ∧
      (∀ (i r v : ℕ),regs[i]?=some r → vals[i]?=some v → d.mem r=v) ∧ d.mem 63=base ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀ j,j∉regs → d.mem j=s.mem j := by
  induction regs generalizing vals offset s with
  | nil => exact ⟨s,.skip s,fun _ _ _ h=>by simp at h,ptr,rfl,rfl,fun _ _=>rfl⟩
  | cons r rs ih =>
    cases vals with
    | nil => simp at len
    | cons h hs =>
      obtain ⟨noDup,nodup⟩:=List.nodup_cons.mp nd
      have rLo:=small r (by simp)
      have hFit:=values h (by simp)
      rw [List.length_cons] at fit
      have key := atAddr offset ptr
      have hit : s.mem (base+offset)=h := by simpa using stored 0 (by simp)
      let a:=s.put r h
      have first : BEval R (.set r (.load (NativeErrataCallFrame.address offset))) s 1 a := by
        have check:=addrSmall ptr (by omega : base+offset < R)
        have lo : 128 ≤ (NativeErrataCallFrame.address offset).eval s.mem := by rw [key];omega
        have v : s.mem ((NativeErrataCallFrame.address offset).eval s.mem) < R := by rwa [key,hit]
        have direct : BEval R (.set r (.load (NativeErrataCallFrame.address offset))) s 1 (s.put r (s.mem ((NativeErrataCallFrame.address offset).eval s.mem))) :=
          .set ⟨check,Or.inr lo,v⟩
        simpa only [key,hit] using direct
      have same (j : ℕ) (h : j≠r) : a.mem j=s.mem j := by simp [a,NatState.put,Function.update_of_ne h]
      have tailData : wordsAt a.mem (base+(offset+1)) hs := by
        intro i ib
        have old:=stored (i+1) (by simp;omega)
        rw [same _ (by omega),show base+(offset+1)+i=base+offset+(i+1) by omega]
        exact old
      obtain ⟨d,run,done,baseD,ip,ot,preserve⟩:=ih hs (offset+1) a (by omega)
        ((same 63 (by omega)).trans ptr) (by simpa using len) nodup
        (fun j mem=>small j (List.mem_cons_of_mem _ mem)) (fun j mem=>values j (List.mem_cons_of_mem _ mem)) tailData
      refine ⟨d,?_,?_,baseD,ip,ot,?_⟩
      · rw [restore,List.length_cons,show rs.length+1=1+rs.length by omega]
        exact .seq first run
      · intro i q v getReg getValue
        cases i with
        | zero =>
          have qr : r=q := Option.some.inj getReg
          have hv : h=v := Option.some.inj getValue
          subst q v
          simpa [a,NatState.put] using preserve r noDup
        | succ i => exact done i q v getReg getValue
      · intro j out
        have both : j≠r ∧ j∉rs := by simpa using out
        exact (preserve j both.2).trans (same j both.1)

theorem solution : NativeErrataCallFrame.Spec := by
  refine ⟨fun R base offset regs s=>saveBlock R base regs offset s,
    fun R base offset regs vals s=>restoreBlock R base regs vals offset s,?_⟩
  intro offset regs low
  induction regs generalizing offset with
  | nil => exact ⟨trivial,trivial⟩
  | cons r rs ih =>
    have rLo:=low r (by simp)
    have more:=ih (offset+1) (fun j h=>low j (List.mem_cons_of_mem _ h))
    refine ⟨⟨?_,more.1⟩,⟨?_,more.2⟩⟩
    · dsimp [NativeErrataCallFrame.address,Cmd.room,Expr.need]
      omega
    · dsimp [NativeErrataCallFrame.address,Cmd.room,Expr.need]
      omega
