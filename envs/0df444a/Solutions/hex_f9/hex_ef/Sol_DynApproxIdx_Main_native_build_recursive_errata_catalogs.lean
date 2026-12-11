-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_recursive_errata_catalogs
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:59:23.158465+00:00
-- url     : https://prove2.me/submissions/765fa042-3a01-4d7a-b35f-45dc2e064ee1

import Definitions.hex_4a.hex_29.Def_DynApproxIdx_Main_NativeErrataBuildCatalogs
import Theorems.hex_6e.hex_26.Thm_DynApproxIdx_Main_native_run_errata_catalog_task_stack
import Theorems.hex_6d.hex_61.Thm_DynApproxIdx_Main_native_execute_errata_terminal_task
import Theorems.hex_a5.hex_1b.Thm_DynApproxIdx_Main_native_execute_errata_family_task
import Theorems.hex_01.hex_b7.Thm_DynApproxIdx_Main_native_dispatch_errata_catalog_tasks

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataBuildCatalogs DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataTaskStackIO (layout slot ofTask)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident descriptor)
open DynApproxIdx.Main.NativeErrataCatalogTasks (Task advance)
open DynApproxIdx.Main.NativeErrataPruneCatalogTasks (prune active data)
open DynApproxIdx.Main.NativeErrataFamilyTask (Plan)
open DynApproxIdx.Main.NativeErrataRunCatalogStack (logical)
open DynApproxIdx.Main.NativeErrataTaskDispatch (branch)
set_option maxHeartbeats 1500000

private theorem matchingFamily (back edit : Bool) (p q : Plan) (cmp : Cmd)
    (rootEq : q.root.spill=p.root.spill) (suffixEq : q.suffix.spill=p.suffix.spill) :
    NativeErrataFamilyTask.program back edit q cmp=NativeErrataFamilyTask.program back edit p cmp := by
  simp only [NativeErrataFamilyTask.program,NativeErrataPreparedFamilyRoot.program,
    NativeErrataDepthSuffixPass.program,NativeErrataDepthSuffixPass.iteration,NativeErrataProcessDepthSuffix.program,
    NativeErrataAllocateDepthSuffix.program,NativeErrataFamilyTask.stages]
  rw [rootEq,suffixEq]

theorem solution : NativeErrataBuildCatalogs.Spec := by
  constructor
  · intro back edit p cmp base I done stack s ready
    let sorted:=NativeErrataTerminalTask.sorted cmp
    let raw:=NativeErrataTerminalTask.raw
    let family:=NativeErrataFamilyTask.program back edit p cmp
    let R:=cap p.root.σ
    have input : NativeErrataRunCatalogStack.Input edit R base p.root.frame sorted raw family I done stack s := by
      refine ⟨ready.lower,ready.frameFit,ready.invariant,ready.active,ready.memory,?_⟩
      intro ds x rest u v state live older known vi vo preserve
      have casesReady:=ready.afterPop ds x rest u v state live older known vi vo preserve
      cases path : x.task with
      | root budget reach rows =>
        cases budget with
        | zero =>
          simp only [Cases,path] at casesReady
          obtain ⟨src,dst,root,m,a,refs,decode,cmpEq,semantics,start⟩:=casesReady
          obtain ⟨cost,d,_,run,_,output,di,doo⟩:=native_execute_errata_terminal_task.2.1 back p.root.σ p.root.frame
            base rest.length x.table src dst root m a ds.flatten refs decode
            (target edit I ds rest (.root 0 reach rows)) v start
          refine ⟨cost,d,[],?_,?_,?_,di,doo⟩
          · simpa only [path,branch,sorted,cmpEq] using run
          · by_cases yes : NativeErrataPruneCatalogTasks.keep rows=true <;> simp [logical,prune,advance,active,data,yes]
          · simpa only [target,path,List.nil_append] using output
        | succ k =>
          simp only [Cases,path] at casesReady
          obtain ⟨on,fit,kFit,rFit,tableFit,nFit,close⟩:=casesReady
          have decoded : NativeErrataTaskStackIO.fields.map v.mem=(ofTask x.table (.root (k+1) reach rows)).words := by
            simpa only [descriptor,path] using known
          obtain ⟨d,requeue,regs,word,di,doo,heap⟩:=native_dispatch_errata_catalog_tasks.1 edit R base rest.length
            p.root.frame x.table k reach rows v live ready.lower fit ready.frameFit decoded kFit rFit tableFit nFit
          refine ⟨13,d,[convert edit x.table k reach rows],?_,?_,?_,di,doo⟩
          · simpa only [path,branch] using requeue
          · have keep : NativeErrataPruneCatalogTasks.keep rows=true := on
            simp [prune,advance,logical,convert,active,data,keep]
          · simpa only [path,List.singleton_append] using close d regs word heap
      | layer budget lower reach rows =>
        cases reach with
        | zero =>
          simp only [Cases,path] at casesReady
          obtain ⟨root,a,xs,semantics,start⟩:=casesReady
          obtain ⟨d,run,_,output,di,doo⟩:=native_execute_errata_terminal_task.1 back R p.root.frame base rest.length
            x.table root a ds.flatten xs (target edit I ds rest (.layer budget lower 0 rows)) v start
          refine ⟨14*xs.length+22,d,[],?_,?_,?_,di,doo⟩
          · simpa only [path,branch,raw] using run
          · by_cases yes : NativeErrataPruneCatalogTasks.keep rows=true <;> simp [logical,prune,advance,active,data,yes]
          · simpa only [target,path,List.nil_append] using output
        | succ reach =>
          simp only [Cases,path] at casesReady
          obtain ⟨q,lex,name,inv,xs,decode,h,dbs,V,A,B,C,a,queueAt,costs,O,widthEq,frameEq,_,rootEq,suffixEq,cmpEq,semantics,start,close⟩:=
            casesReady
          obtain ⟨cost,_,d,_,qs,_,run,regs,stored,kids,output,di,doo⟩:=native_execute_errata_family_task.1 back edit q lex name inv
            xs decode h (@dbs) V A B C a ds.flatten base budget lower reach rest queueAt costs O v start
          let children:=NativeErrataChildQueues.finalOrder qs []
          have finish : logical children=(prune edit (.layer budget lower (reach+1) rows)).2 := by
            simpa only [logical,children,semantics] using kids
          refine ⟨cost,d,children,?_,by simpa only [path] using finish,?_,di,doo⟩
          · simpa only [path,branch,family,R,widthEq,cmpEq,matchingFamily back edit p q cmp rootEq suffixEq] using run
          · 
            exact close children d (by simpa only [frameEq,children] using regs) stored finish (by rwa [←semantics])
    exact native_run_errata_catalog_task_stack.1 edit R base p.root.frame sorted raw family I done stack s input
  · intro back edit p cmp room
    exact native_run_errata_catalog_task_stack.2 edit _ _ _ (native_execute_errata_terminal_task.2.2.2 cmp room)
      native_execute_errata_terminal_task.2.2.1 (native_execute_errata_family_task.2 back edit p cmp room)
