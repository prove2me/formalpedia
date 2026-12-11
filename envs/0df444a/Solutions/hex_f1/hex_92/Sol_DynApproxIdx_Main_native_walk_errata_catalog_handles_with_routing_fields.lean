-- Prove2me | solution 1 for DynApproxIdx.Main.native_walk_errata_catalog_handles_with_routing_fields
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:42:05.124787+00:00
-- url     : https://prove2.me/submissions/8680a6ac-ca2c-45be-be77-61fc3f0ea34b

import Definitions.hex_c0.hex_d0.Def_DynApproxIdx_Main_NativeErrataCatalogWalkRouting
import Theorems.hex_4c.hex_26.Thm_DynApproxIdx_Main_native_visit_errata_catalog_handles_with_routing_fields

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCatalogWalkRouting DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataCatalogVisit (layout)
open DynApproxIdx.Main.NativeErrataCatalogHandles (handlesOf)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataCatalogWalkRouting.Spec := by
  constructor
  · intro R frame table start bank queue bs ids log sub pivot subCost pivotCost I s ready
    let estimate:=budget subCost pivotCost
    have bound := ready.finite
    have go (n i : ℕ) (u : NatState) (fuel : log.length-i=n) (le : i ≤ log.length)
        (regs : layout frame queue table start bank i log.length u)
        (current : I ((log.take i).flatMap handlesOf) u) :
        ∃ (time : ℕ) (d : NatState),time ≤ ((log.drop i).map estimate).sum+1 ∧
          BEval R (program sub pivot) u time d ∧ layout frame queue table start bank log.length log.length d ∧
          I (log.flatMap handlesOf) d ∧ d.input=u.input ∧ d.output=u.output := by
      induction n generalizing i u with
      | zero =>
        have endAt : i=log.length := by omega
        subst i
        have ri := regs.2.2.2.1
        have rn := regs.2.2.2.2.2.2
        have check : (reg 41).small R u.mem ∧ (reg 44).small R u.mem :=
          ⟨⟨Or.inl (by decide),ri.symm ▸ bound⟩,Or.inl (by decide),rn.symm ▸ bound⟩
        have stop : (reg 44).eval u.mem ≤ (reg 41).eval u.mem := by change u.mem 44 ≤ u.mem 41;rw [ri,rn]
        exact ⟨1,u,by omega,.stop check stop,regs,by simpa using current,rfl,rfl⟩
      | succ n ih =>
        have lt : i < log.length := by omega
        let job:=log[i]
        have atJob : log[i]?=some job := List.getElem?_eq_getElem lt
        obtain ⟨a,v,ab,next,regsV,currV,vi,vo⟩:=native_visit_errata_catalog_handles_with_routing_fields.1
          R frame table start bank queue i bs ids log job sub pivot (subCost job) (pivotCost job) I
          ((log.take i).flatMap handlesOf) u (ready.step i job u atJob regs current)
        have nextOrder : (log.take (i+1)).flatMap handlesOf=(log.take i).flatMap handlesOf++handlesOf job := by
          rw [List.take_succ_eq_append_getElem lt,List.flatMap_append]
          simp [job]
        obtain ⟨b,d,bb,recurse,final,complete,di,doo⟩:=ih (i+1) v (by omega) (by omega) regsV (by rwa [nextOrder])
        have ri := regs.2.2.2.1
        have rn := regs.2.2.2.2.2.2
        have check : (reg 41).small R u.mem ∧ (reg 44).small R u.mem :=
          ⟨⟨Or.inl (by decide),ri.symm ▸ (lt.trans bound)⟩,Or.inl (by decide),rn.symm ▸ bound⟩
        have loop : (reg 41).eval u.mem < (reg 44).eval u.mem := by change u.mem 41 < u.mem 44;rwa [ri,rn]
        refine ⟨1+a+b,d,?_,.more check loop next recurse,final,complete,di.trans vi,doo.trans vo⟩
        rw [List.drop_eq_getElem_cons lt,List.map_cons,List.sum_cons]
        change 1+a+b ≤ (42+subCost job+pivotCost job)+((log.drop (i+1)).map estimate).sum+1
        omega
    obtain ⟨time,d,b,run,final,out,ip,ot⟩:=go log.length 0 s (by simp) (Nat.zero_le _) ready.initialized (by simpa using ready.valid)
    exact ⟨time,d,by simpa [estimate] using b,run,final,out,ip,ot⟩
  · intro sub pivot subRoom pivotRoom
    exact ⟨by decide,native_visit_errata_catalog_handles_with_routing_fields.2 sub pivot subRoom pivotRoom⟩
