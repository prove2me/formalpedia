-- Prove2me | solution 1 for DynApproxIdx.Main.native_charge_errata_task_trace
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:54:06.061209+00:00
-- url     : https://prove2.me/submissions/5acac874-6b5f-432d-82fe-591eb20bf350

import Definitions.hex_e0.hex_48.Def_DynApproxIdx_Main_NativeErrataTraceCharge
import Theorems.hex_ea.hex_2b.Thm_DynApproxIdx_Main_native_prune_empty_errata_catalog_tasks
import Theorems.hex_1f.hex_c9.Thm_DynApproxIdx_Main_native_bound_errata_catalog_stack_work

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataTraceCharge
open DynApproxIdx.Main.NativeErrataCatalogTasks (Task)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident)
open DynApproxIdx.Main.NativeErrataRunCatalogStack (Trace logical pending)
open DynApproxIdx.Main.NativeErrataPruneCatalogTasks (prune catalogs)
open DynApproxIdx.Main.NativeErrataCatalogStack (potential)

private theorem addCharges (edit : Bool) (trace : List (Resident×ℕ)) :
    charged edit trace=trace.length+debit edit trace := by
  induction trace with
  | nil => rfl
  | cons x xs ih =>
    simp only [charged,debit,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

private theorem sumWork (edit : Bool) (C : ℕ) (trace : List (Resident×ℕ)) (bound : ∀x∈trace,x.2≤C*(1+weight edit x.1)) :
    (trace.map fun x=>13+x.2).sum ≤ 13*trace.length+C*charged edit trace := by
  induction trace with
  | nil => simp [charged]
  | cons x xs ih =>
    have head := bound x (by simp)
    rw [Nat.mul_add,Nat.mul_one] at head
    have tail := ih (fun y h=>bound y (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons,List.length_cons,charged,Nat.mul_add] at tail ⊢
    omega

theorem solution : NativeErrataTraceCharge.Spec := by
  have exactRows (edit : Bool) (stack : List Resident) (trace : List (Resident×ℕ)) (run : Trace edit stack trace) :
      debit edit trace=rows edit stack := by
    induction run with
    | done => rfl
    | step x xs children cost tail transformed _ ih =>
      have jobs := (native_prune_empty_errata_catalog_tasks.1 edit x.task).1
      unfold rows pending logical at ih ⊢
      rw [List.map_append,←logical,transformed,List.flatMap_append,List.flatten_append,List.length_append] at ih
      unfold debit
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append]
      change weight edit x+debit edit tail=(catalogs edit x.task++(List.map Resident.task xs).flatMap (catalogs edit)).flatten.length
      rw [ih,jobs,List.flatten_append,List.length_append]
      simp only [weight,List.flatten_append,List.length_append]
      omega
  refine ⟨exactRows,?_⟩
  intro edit stack trace C traceOK lengthOK localBound
  have n := exactRows edit stack trace traceOK
  have total := addCharges edit trace
  have forest := native_bound_errata_catalog_stack_work.2.2 edit (logical stack)
  change potential edit (logical stack)≤2*rows edit stack at forest
  have credits : charged edit trace≤3*rows edit stack := by omega
  have work := sumWork edit C trace localBound
  have p := Nat.mul_le_mul_left 13 (lengthOK.trans forest)
  have q := Nat.mul_le_mul_left C credits
  refine ⟨credits,?_⟩
  rw [Nat.add_mul]
  simp only [←Nat.mul_assoc] at q p
  rw [Nat.mul_comm C 3] at q
  omega
