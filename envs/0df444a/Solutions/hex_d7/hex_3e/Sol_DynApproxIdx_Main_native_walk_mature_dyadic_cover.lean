-- Prove2me | solution 1 for DynApproxIdx.Main.native_walk_mature_dyadic_cover
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:44:16.402864+00:00
-- url     : https://prove2.me/submissions/46d3a8de-47d3-4437-a215-76baad690ccd

import Definitions.hex_d5.hex_15.Def_DynApproxIdx_Main_NativeWalkDyadicCover
import Theorems.hex_10.hex_79.Thm_DynApproxIdx_Main_native_walk_mature_dyadic_cover_row
import Theorems.hex_b4.hex_29.Thm_DynApproxIdx_Main_native_compute_dyadic_level_clock

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeWalkDyadicCover
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeDyadicLevelClock (mature coarse)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

private theorem lowerStep {R l : ℕ} {s : NatState} (room : 2<R) (wFit : 2^l<R) (lFit : l<R)
    (wAt : s.mem 41=2^l) (lAt : s.mem 42=l) :
    BEval R lower s 2 ((s.put 41 (2^l/2)).put 42 (l-1)) := by
  let x:=s.put 41 (2^l/2)
  have ex₁ : (reg 41/2).eval s.mem=2^l/2 := by change s.mem 41/2=_;rw [wAt]
  have ex₂ : (reg 42-1).eval x.mem=l-1 := by
    change x.mem 42-1=_
    rw [(updateAway _ _ _ _ (by decide)).trans lAt]
  have st₁ : BEval R (.set 41 (reg 41/2)) s 1 x := by
    change BEval _ _ _ _ (s.put 41 (2^l/2))
    rw [←ex₁]
    exact .set ⟨⟨.inl (by decide),wAt.symm ▸ wFit⟩,room⟩
  have st₂ : BEval R (.set 42 (reg 42-1)) x 1 (x.put 42 (l-1)) := by
    rw [←ex₂]
    exact .set ⟨⟨.inl (by decide),((updateAway s 41 42 (2^l/2) (by decide)).trans lAt).symm ▸ lFit⟩,
      by change 1<R;omega⟩
  exact .seq st₁ st₂

private theorem rowCost (n l rate : ℕ) : NativeWalkDyadicCoverRow.work n (2^l) (fun _=>rate) ≤ 5+3*(rate+2) := by
  have bound := (native_compute_dyadic_level_clock.2.2.2 n l).2.2
  unfold NativeWalkDyadicCoverRow.work NativeWalkDyadicCoverRow.indices
  rw [List.map_const',List.sum_replicate,List.length_range']
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

private theorem stopRun {R : ℕ} {inspect : Cmd} {s : NatState} (big : 2<R) (zero : s.mem 41=0) :
    BEval R (program inspect) s 1 s := by
  have small : (Expr.lit 0).small R s.mem ∧ (reg 41).small R s.mem :=
    ⟨by change 0<R;omega,⟨.inl (by decide),zero.symm ▸ (by omega : 0<R)⟩⟩
  have stop : (reg 41).eval s.mem ≤ (Expr.lit 0).eval s.mem := by change s.mem 41 ≤ 0;omega
  exact .stop small stop

private theorem runRows {R n rate : ℕ} {inspect : Cmd} {J : List DelayedDyadic.Block → NatState → Prop}
    (ok : Workflow R n rate inspect J) (l : ℕ) (p : List DelayedDyadic.Block) (s : NatState)
    (a : 2^l<R) (b : l<R) (nAt : s.mem 40=n) (wAt : s.mem 41=2^l) (lAt : s.mem 42=l) (inv : J p s) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ allowance (l+1) rate ∧ BEval R (program inspect) s cost d ∧
      J (p++DelayedDyadic.levels n 0 (l+1)) d ∧ d.mem 40=n ∧ d.mem 41=0 ∧ d.mem 42=0 := by
  obtain ⟨t,v,T,st,active,nV,wV,lV,_⟩:=native_walk_mature_dyadic_cover_row.1 R n l s inspect (fun _=>rate) _
    (ok.row l p s a b inv nAt wAt lAt)
  have tBound := T.trans (rowCost n l rate)
  have here : J (p++DelayedDyadic.row n l) v := by
    rw [(native_compute_dyadic_level_clock.2.2.2 n l).1]
    exact active
  let x:=(v.put 41 (2^l/2)).put 42 (l-1)
  have nX : x.mem 40=n := (updateAway _ _ _ _ (by decide)).trans ((updateAway _ _ _ _ (by decide)).trans nV)
  have wX : x.mem 41=2^l/2 := (updateAway _ _ _ _ (by decide)).trans (updateAt _ _ _)
  have lX : x.mem 42=l-1 := updateAt _ _ _
  have xInv := ok.lower _ _ here (2^l/2) (l-1)
  have changed : BEval R lower v 2 x := lowerStep ok.fits.1 a b wV lV
  have g : (Expr.lit 0).small R s.mem ∧ (reg 41).small R s.mem :=
    ⟨by change 0<R;have := ok.fits.1;omega,⟨.inl (by decide),wAt.symm ▸ a⟩⟩
  have nonzero : (Expr.lit 0).eval s.mem < (reg 41).eval s.mem := by change 0<s.mem 41;rw [wAt];positivity
  have combine (h : ℕ) : DelayedDyadic.levels n 0 (h+1) =
      DelayedDyadic.row n h ++ DelayedDyadic.levels n 0 h := by
    have rowAppend (y z : ℕ) : DelayedDyadic.levels n y (z+1) =
        DelayedDyadic.row n (y+z)++DelayedDyadic.levels n y z := by
      induction z generalizing y with
      | zero => simp [DelayedDyadic.levels]
      | succ z ih =>
        rw [DelayedDyadic.levels, ih]
        change DelayedDyadic.row n (y+1+z) ++ _ ++ _ = _
        rw [List.append_assoc,show y+1+z=y+(z+1) by omega]
        rfl
    simpa using rowAppend 0 h
  cases l with
  | zero =>
    have w0 : x.mem 41=0 := by simpa using wX
    refine ⟨1+(t+2)+1,x,?_,.more g nonzero (.seq st changed) (stopRun ok.fits.1 w0),
      ?_,nX,w0,by simpa using lX⟩
    · unfold allowance
      omega
    · rw [combine]
      simpa [DelayedDyadic.levels,x] using xInv
  | succ h =>
    have wNext : 2^(h+1)/2=2^h := by rw [pow_succ];omega
    have good : 2^h<R := by rw [pow_succ] at a;omega
    obtain ⟨z,d,cap,exec,finish,nD,wD,lD⟩:=
      runRows ok h (p++DelayedDyadic.row n (h+1)) x good (by omega) nX (wX.trans wNext) (by simpa using lX) xInv
    refine ⟨1+(t+2)+z,d,?_,.more g nonzero (.seq st changed) exec,?_,nD,wD,lD⟩
    · unfold allowance at cap ⊢
      rw [Nat.add_mul]
      omega
    · rw [combine,←List.append_assoc]
      exact finish
termination_by l

theorem solution : NativeWalkDyadicCover.Spec := by
  constructor
  · intro R n depth rate inspect J s ok a b nAt wAt lAt inv
    simpa using runRows ok depth [] s a b nAt wAt lAt inv
  · intro inspect ok
    refine ⟨by dsimp [Expr.need];decide,native_walk_mature_dyadic_cover_row.2 inspect ok,?_⟩
    dsimp [lower,Cmd.room,Expr.need]
    decide
