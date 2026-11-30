-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HS_eq_HL2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:48.882348+00:00
-- url     : https://prove2.me/submissions/67c29057-6114-46a8-9e48-cb0c0a788238

module
public import Mathlib
public import Definitions.hex_fb.hex_2a.Def_SumDifference_LinearFormsEntropy
public import Definitions.hex_35.hex_37.Def_SumDifference_LinearFormsPairs
public import Theorems.hex_24.hex_4b.Thm_SumsDifferences_CoupledForms_lookup_zip_eq
public import Theorems.hex_43.hex_7e.Thm_SumsDifferences_CoupledForms_pw_nonneg
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp


set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.CoupledForms
open NonShannon
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledForms
theorem _root_.solution (Γ : Finset (G × G)) (cv₁ cv₂ : Fin 5 → V4) (Ls : List (Fin 5)) :
    HS (Γ ×ˢ Γ) (pw Γ) (fun j q => (form (cv₁ j) q, form (cv₂ j) q)) Ls.toFinset
      = HL Γ (Ls.map cv₁ ++ Ls.map cv₂) := by
  classical
  refine pushEntropy_eq_of_comp (pw_nonneg Γ)
    (fun t => Ls.map (fun j => (t j).1) ++ Ls.map (fun j => (t j).2))
    (fun y => fun j => if j ∈ Ls.toFinset then
      (((Ls.zip (y.take Ls.length)).lookup j).getD 0,
       ((Ls.zip (y.drop Ls.length)).lookup j).getD 0) else 0) ?_ ?_
  · intro q _
    simp only [List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      simp [hj]
    · refine List.map_congr_left fun j hj => ?_
      simp [hj]
  · intro q _
    funext j
    by_cases hj : j ∈ Ls
    · simp only [List.mem_toFinset, hj, if_true, List.map_map, List.map_append]
      rw [List.take_left' (by simp), List.drop_left' (by simp)]
      refine Prod.ext ?_ ?_
      · exact lookup_zip_eq Ls (fun j => form (cv₁ j) q) hj
      · exact lookup_zip_eq Ls (fun j => form (cv₂ j) q) hj
    · simp [hj]
end SumsDifferences.CoupledForms
