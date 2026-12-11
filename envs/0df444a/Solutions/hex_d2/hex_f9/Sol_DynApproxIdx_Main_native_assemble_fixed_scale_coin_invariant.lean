-- Prove2me | solution 1 for DynApproxIdx.Main.native_assemble_fixed_scale_coin_invariant
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:50:07.002765+00:00
-- url     : https://prove2.me/submissions/0ee301b5-d719-45b8-b6b8-ed782aabb3a5

import Definitions.hex_a2.hex_21.Def_DynApproxIdx_Main_NativeAssembleCoinFixedScale
import Theorems.hex_65.hex_e6.Thm_DynApproxIdx_Main_native_fixed_scale_operation_dispatch
import Theorems.hex_57.hex_0e.Thm_DynApproxIdx_Main_native_complete_operation_from_linked_traces

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeAssembleCoinFixedScale
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc Header Result charge overhead widthD)
open DynApproxIdx.Main.NativeRestrictedTrace (Trace OperationResult)
open DynApproxIdx.Main.NativeAssembleFixedScale (RunHandler)
set_option maxHeartbeats 2600000

private theorem cellsMono {n m : ℕ∞} {r : ℝ} (le : n ≤ m) (ok : LeReal m r) : LeReal n r := by
  obtain ⟨i,rfl,cap⟩:=ok
  obtain ⟨j,rfl⟩:=ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top i) le)
  exact ⟨j,rfl,(Nat.cast_le.mpr (ENat.natCast_le_natCast.mp le)).trans cap⟩

private theorem routeIntoHandler {w : ℕ} (P : Program) (η : ℕ→BitVec w) (I : ℕ → Config w → Prop)
    (c : Config w) (o : Op) (front k i : ℕ) (T : List ℕ) (space rate : ℝ) (good : Prop)
    (frontCost : front ≤ overhead+4*charge k T.length o)
    (startEarly : ∀t<front,¬IsCompleted P (run P η (feed c o.words) t))
    (startSpace : ∀t≤front,LeReal (usedCells (run P η (feed c o.words) t)) space)
    (unchanged : (run P η (feed c o.words) front).output=c.output)
    (finish : RunHandler P η I i k T o space (rate-(overhead+4*charge k T.length o : ℝ)) good (run P η (feed c o.words) front)) :
    ∃ (t : ℕ) (v : Config w) (out : List ℕ), Trace P η (feed c o.words) v space t ∧ I (i+1) v ∧
      v.output=c.output++out ∧ OperationResult k T o out ∧ (good → (t : ℝ)≤rate) := by
  obtain ⟨t,out,last,before,peak,next,printed,correct,bound⟩:=finish
  have work := native_complete_operation_from_linked_traces w P η (feed c o.words) front t space last startEarly before startSpace peak
  refine ⟨front+t,_,out,work,next,printed.trans (congrArg (·++out) unchanged),correct,?_⟩
  intro event
  have f : (front : ℝ) ≤ overhead+4*charge k T.length o := by exact_mod_cast frontCost
  have b := bound event
  push_cast
  linarith

theorem solution : NativeAssembleCoinFixedScale.Spec := by
  intro c e b levels power update query K d assumed
  obtain ⟨positive,minWidth,readAt,ready⟩:=assumed
  let P:=machine levels power update query
  let entry:=startPc levels power
  let upd:=endPc entry
  let hard:=upd+(update upd).length
  refine ⟨positive,?_⟩
  intro k hk s σ allowed w width
  let L:=Real.logb 2 s
  let F:=c^k*L^k/(Nat.factorial k : ℝ)
  let space:=K*s*F*L^e
  obtain ⟨good,I,risk,init,conditions⟩:=ready k hk s σ allowed w width
  refine ⟨good,I,risk,init,?_⟩
  intro η i o v present hold
  obtain ⟨pcAt,header,spaceAt,handlers⟩:=conditions η i o v present hold
  have dispatch := native_fixed_scale_operation_dispatch levels power update query
  have widthReady := (Nat.mul_le_mul_right (Nat.clog 2 (s+maxLen k σ+maxWord σ+3)) minWidth).trans width
  have domain := dispatch.1 s k σ i w o hk allowed present widthReady
  obtain ⟨front,frontCost,hit,early,peak⟩:=dispatch.2.2.1 _ w k i (textAt σ i) [] o domain
    η (feed v o.words) pcAt (by simp [feed]) header
  let u:=run P η (feed v o.words) front
  let T:=textAt σ i
  let rate:=K*(F+queryCharge k σ i)*L^e
  have frontSpace (j : ℕ) (hj : j≤front) : LeReal (usedCells (run P η (feed v o.words) j)) space :=
    cellsMono (peak j hj).2 spaceAt
  have handoff : Handoff entry upd hard k i o T space v u :=
    ⟨hit,(peak front le_rfl).1,frontSpace front le_rfl⟩
  have done (go : u.pc=entry) (drained : u.input=[]) : IsCompleted P u :=
    ⟨⟨0,go.symm ▸ readAt⟩,drained⟩
  cases o with
  | ins pos x =>
    have result : u.pc=upd ∧ (u.mem 45).toNat=pos ∧ (u.mem 46).toNat=x ∧ u.input=[] ∧ u.output=v.output ∧
        ∀j,128 ≤ j → u.mem j=v.mem j := hit.2.2.2
    exact routeIntoHandler P η (I η) v (.ins pos x) front k i T space rate (η∈good) frontCost early frontSpace
      result.2.2.2.2.1 (handlers.update (by intro a b h;cases h) u handoff)
  | del pos =>
    have result : u.pc=upd ∧ (u.mem 45).toNat=pos ∧ u.input=[] ∧ u.output=v.output ∧
        ∀j,128 ≤ j → u.mem j=v.mem j := hit.2.2.2
    exact routeIntoHandler P η (I η) v (.del pos) front k i T space rate (η∈good) frontCost early frontSpace
      result.2.2.2.1 (handlers.update (by intro a b h;cases h) u handoff)
  | qry κ pat =>
    have result := hit.2.2.2
    change (match directCount k T.length pat.length κ with
      | none=>u.pc=hard ∧ (u.mem 0).toNat=pat.length ∧ u.input=pat++[] ∧ u.output=v.output ∧ ∀j,128 ≤ j → u.mem j=v.mem j
      | some count=>u.pc=entry ∧ u.input=[] ∧ u.output=v.output++(List.range count).reverse ∧
        AnswerOK k pat T (List.range count).reverse κ ∧ (u.mem (FixedScaleController.header+2)).toNat=i+1 ∧
        ∀j,128 ≤ j → j≠FixedScaleController.header+2 → u.mem j=v.mem j) at result
    cases how : directCount k T.length pat.length κ with
    | none =>
      rw [how] at result
      exact routeIntoHandler P η (I η) v (.qry κ pat) front k i T space rate (η∈good) frontCost early frontSpace
        result.2.2.2.1 (handlers.query κ pat rfl how u handoff)
    | some count =>
      rw [how] at result
      obtain ⟨endPC,noInput,printed,correct,_,_⟩:=result
      obtain ⟨next,bound⟩:=handlers.direct κ pat count rfl how u handoff
      have finalSpace (j : ℕ) (h : j≤0) : LeReal (usedCells (run P η u j)) space := by
        have eq : j=0 := by omega
        subst j
        simpa [run,u] using frontSpace front le_rfl
      have work := native_complete_operation_from_linked_traces w P η (feed v (DynApproxIdx.Main.Op.qry κ pat).words) front 0 space
        (done endPC noInput) early (by omega) frontSpace finalSpace
      refine ⟨front,u,(List.range count).reverse,by simpa [u,run] using work,next,printed,correct,?_⟩
      intro event
      exact (by exact_mod_cast frontCost : (front : ℝ) ≤ overhead+4*charge k T.length (.qry κ pat)).trans (bound event)
