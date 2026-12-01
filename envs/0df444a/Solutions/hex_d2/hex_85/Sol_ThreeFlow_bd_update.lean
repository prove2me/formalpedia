-- Prove2me | solution 1 for ThreeFlow.bd_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:45.173695+00:00
-- url     : https://prove2.me/submissions/193b9efa-f274-423a-853c-bd7efd95f874

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Theorems.hex_15.hex_ed.Thm_ThreeFlow_bd_eq_sum_kappa
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (g : E → ZMod 3) (e : E) (x : ZMod 3) (v : V) :
    M.bd (Function.update g e x) v + kappa M g v e =
      M.bd g v + kappa M (Function.update g e x) v e := by
  have hag : AgreeOff M M {e} := fun _ _ => ⟨Iff.rfl, fun _ => ⟨rfl, rfl⟩⟩
  rw [bd_eq_sum_kappa M _ v (insert e M.act) (subset_insert _ _),
    bd_eq_sum_kappa M g v (insert e M.act) (subset_insert _ _)]
  rw [← add_sum_erase _ _ (mem_insert_self e M.act), ← add_sum_erase _ _ (mem_insert_self e M.act)]
  have : ∑ x_1 ∈ (insert e M.act).erase e, kappa M (Function.update g e x) v x_1 =
      ∑ x_1 ∈ (insert e M.act).erase e, kappa M g v x_1 :=
    sum_congr rfl fun e' he' => kappa_congr_val (Function.update_of_ne (ne_of_mem_erase he') _ _)
  rw [this]
  ring
end ThreeFlow
