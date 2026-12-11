-- Prove2me | solution 1 for DynApproxIdx.Main.native_rebind_errata_majority_to_original_order
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:35:05.449777+00:00
-- url     : https://prove2.me/submissions/a2ed87ad-68dd-4582-8b04-f9195dfa54d9

import Definitions.hex_e0.hex_e5.Def_DynApproxIdx_Main_NativeErrataRebindMajority

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataRebindMajority DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot put)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem stored {R g : ℕ} (s : NatState) (r v : ℕ) (r6 : s.mem 6=g) (rlo : 128 ≤ g)
    (room : g+r < R) (hit : s.mem (g+r)=v) (fit : v < R) :
    val R s (value r) v := by
  have addr : (slot r).eval s.mem=g+r := by change s.mem 6+r=g+r;rw [r6]
  refine ⟨?_,?_,?_,?_⟩
  · change s.mem ((slot r).eval s.mem)=v
    rw [addr,hit]
  · exact ⟨⟨Or.inl (by decide),r6 ▸ (by omega)⟩,by change r < R;omega⟩
  · rw [addr]
    exact Or.inr (by omega)
  · rw [addr,hit]
    exact fit

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2


private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]

private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩


private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2



private theorem slotVal {R g k : ℕ} (s : NatState) (gReg : s.mem 6=g) (gLo : 128 ≤ g) (bound : g+k < R) :
    val R s (slot k) (g+k) := by
  apply addVal (regVal s 6 g (by decide) gReg (by omega)) (literal s (by omega : k < R))

theorem solution : NativeErrataRebindMajority.Spec := by
  constructor
  · intro R g sorted original rank count row s ready
    obtain ⟨floor,high⟩:=ready.header
    obtain ⟨sl,sh,ol,oh,fit⟩:=ready.bounds
    obtain ⟨gReg,tableReg,rankReg,countReg,orderReg⟩:=ready.selects
    have away:=ready.apart
    let a:=s.put 60 row
    let b:=a.put (original+count) row
    let c:=b.put (g+24) original
    let d:=c.put (g+20) count
    have addr : val R s (value 24+value 20) (sorted+rank) :=
      addVal (stored s 24 sorted gReg floor (by omega) tableReg (by omega))
        (stored s 20 rank gReg floor (by omega) rankReg (by omega))
    have first : BEval R (.set 60 (.load (value 24+value 20))) s 1 a :=
      putValue (loadVal addr (by omega) ready.pointer fit)
    have aReg : a.mem 6=g := gReg
    have a31 : a.mem (g+31)=original := by simpa [a,NatState.put,Function.update_of_ne (by omega : g+31≠60)] using orderReg
    have a25 : a.mem (g+25)=count := by simpa [a,NatState.put,Function.update_of_ne (by omega : g+25≠60)] using countReg
    have savedAt : val R a (value 31+value 25) (original+count) :=
      addVal (stored a 31 original aReg floor (by omega) a31 (by omega))
        (stored a 25 count aReg floor (by omega) a25 (by omega))
    have second : BEval R (.store (value 31+value 25) (reg 60)) a 1 b :=
      storeValue savedAt (regVal a 60 row (by decide) (by simp [a,NatState.put]) fit) (by omega)
    have baseB : b.mem 6=g := by
      simpa [b,NatState.put,Function.update_of_ne (by omega : 6≠original+count)] using aReg
    have keptB : b.mem (g+31)=original := by
      simpa [b,NatState.put,Function.update_of_ne (by omega : g+31≠original+count)] using a31
    have our : val R b (value 31) original := stored b 31 original baseB floor (by omega) keptB (by omega)
    have third : BEval R (put 24 (value 31)) b 1 c :=
      storeValue (slotVal b baseB floor (by omega : g+24 < R)) our (by omega)
    have baseC : c.mem 6=g := by simpa [c,NatState.put,Function.update_of_ne (by omega : 6≠g+24)] using baseB
    have countC : c.mem (g+25)=count := by
      simpa [c,b,NatState.put,Function.update_of_ne (by omega : g+25≠original+count),
        Function.update_of_ne (by omega : g+25≠g+24)] using a25
    have fourth : BEval R (put 20 (value 25)) c 1 d :=
      storeValue (slotVal c baseC floor (by omega : g+20 < R))
        (stored c 25 count baseC floor (by omega) countC (by omega)) (by omega)
    refine ⟨d,.seq first (.seq second (.seq third (.seq fourth (.skip _)))),?_,?_,?_,?_,rfl,rfl,?_⟩
    · simpa [d,NatState.put,Function.update_of_ne (by omega : 6≠g+20)] using baseC
    · simp [d,c,NatState.put]
    · simp [d,NatState.put]
    · simp [d,c,b,NatState.put,Function.update_of_ne (by omega : original+count≠g+20),
        Function.update_of_ne (by omega : original+count≠g+24)]
    · intro j a1 a2 a3 a4
      simp [d,c,b,a,NatState.put,Function.update_of_ne a1,Function.update_of_ne a2,Function.update_of_ne a3,Function.update_of_ne a4]
  · dsimp [program,cmds,value,slot,NativeRopePrefix.put,Cmd.room,Expr.need]
    decide
