-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_errata_payload_row
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:20:46.358558+00:00
-- url     : https://prove2.me/submissions/caacb5cb-bc3e-47da-9439-118c8e7d1b29

import Definitions.hex_d2.hex_e9.Def_DynApproxIdx_Main_NativeErrataPayloadRowInput

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataPayloadRowInput DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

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

theorem solution : NativeErrataPayloadRowInput.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro R ordered table cursor id produced rows links vectors stride x s ready
    obtain ⟨ordLo,tableLo⟩:=ready.low
    obtain ⟨ordHi,tableHi⟩:=ready.addresses
    obtain ⟨rowHi,linkHi,vectorHi,strideHi⟩:=ready.capacity
    obtain ⟨ordReg,tableReg,curReg,outReg,rowsReg,linksReg,vectorsReg,strideReg⟩:=ready.regs
    unfold rowAt at rowHi
    unfold vectorAt at vectorHi
    let a:=s.put 33 x.key.descriptor
    let b:=a.put 41 (rowAt rows produced)
    let c:=b.put 42 (links+produced)
    let e:=c.put 43 (vectorAt vectors stride produced)
    let d:=e.put 44 stride
    have orderAddr := addVal (regVal (R:=R) s 38 ordered (by decide) ordReg (by omega))
      (regVal s 49 cursor (by decide) curReg (by omega))
    have index := loadVal orderAddr (by omega) ready.readRank (by omega)
    have scanned := loadVal (addVal (regVal s 40 table (by decide) tableReg (by omega)) index)
      (by omega) ready.readEntry ready.descriptor
    have fieldOne : BEval R (.set 33 source) s 1 a := putValue scanned
    have bump : val R a (4*reg 50) (4*produced) := by
      refine ⟨?_,by change 4 < R;omega,(regVal a 50 produced (by decide) outReg (by omega)).2⟩
      change 4*a.mem 50=_
      rw [show a.mem 50=produced from outReg]
    have fieldTwo : BEval R (.set 41 (reg 51+4*reg 50)) a 1 b :=
      putValue (addVal (regVal a 51 rows (by decide) rowsReg (by omega)) bump)
    have fieldThree : BEval R (.set 42 (reg 52+reg 50)) b 1 c :=
      putValue (addVal (regVal b 52 links (by decide) linksReg (by omega)) (regVal b 50 produced (by decide) outReg (by omega)))
    have spread : val R c (reg 54*reg 50) (stride*produced) := by
      refine ⟨?_,(regVal c 54 stride (by decide) strideReg strideHi).2,
         (regVal c 50 produced (by decide) outReg (by omega)).2⟩
      change c.mem 54*c.mem 50=_
      rw [show c.mem 54=stride from strideReg,show c.mem 50=produced from outReg]
    have fieldFour : BEval R (.set 43 (reg 53+reg 54*reg 50)) c 1 e :=
      putValue (addVal (regVal c 53 vectors (by decide) vectorsReg (by omega)) spread)
    have fieldFive : BEval R (.set 44 (reg 54)) e 1 d :=
      putValue (regVal e 54 stride (by decide) strideReg strideHi)
    refine ⟨d,.seq fieldOne (.seq fieldTwo (.seq fieldThree (.seq fieldFour (.seq fieldFive (.skip _))))),
      by simp [d,e,c,b,a,NatState.put],by simp [d,e,c,b,NatState.put],by simp [d,e,c,NatState.put],
      by simp [d,e,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
    intro j h
    have neq (k : ℕ) (m : k∈scratch) : j≠k := fun eq=>h (eq ▸ m)
    simp [d,e,c,b,a,NatState.put,Function.update_of_ne (neq 33 (by decide)),Function.update_of_ne (neq 41 (by decide)),
      Function.update_of_ne (neq 42 (by decide)),Function.update_of_ne (neq 43 (by decide)),Function.update_of_ne (neq 44 (by decide))]
  · intro R cursor produced added s wide ci co cur out ad
    let u:=s.put 50 (produced+added)
    let d:=u.put 49 (cursor+1)
    have first : BEval R (.set 50 (reg 50+reg 36)) s 1 u :=
      putValue (addVal (regVal s 50 produced (by decide) out (by omega))
        (regVal s 36 added (by decide) ad (by omega)))
    have second : BEval R (incr 49) u 1 d :=
      putValue (addVal (regVal u 49 cursor (by decide) cur (by omega)) (literal u wide))
    refine ⟨d,.seq first (.seq second (.skip _)),by simp [d,NatState.put],by simp [d,u,NatState.put],rfl,rfl,?_⟩
    intro j p q
    simp [d,u,NatState.put,Function.update_of_ne p,Function.update_of_ne q]
  · dsimp [prepare,source,cmds,Cmd.room,Expr.need]
    decide
  · dsimp [advance,incr,cmds,Cmd.room,Expr.need]
    decide
