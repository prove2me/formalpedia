-- Prove2me | solution 1 for SumsDifferences.CoupledForms.HS_eq_HL4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:46.715044+00:00
-- url     : https://prove2.me/submissions/63c94b0d-1d5e-4ee9-88a0-6be40b55f7e2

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
theorem _root_.solution (Γ : Finset (G × G)) (cv₁ cv₂ cv₃ cv₄ : Fin 5 → V4) (Ls : List (Fin 5)) :
    HS (Γ ×ˢ Γ) (pw Γ)
        (fun j q => ((form (cv₁ j) q, form (cv₂ j) q), (form (cv₃ j) q, form (cv₄ j) q))) Ls.toFinset
      = HL Γ (Ls.map cv₁ ++ Ls.map cv₂ ++ Ls.map cv₃ ++ Ls.map cv₄) := by
  classical
  set n := Ls.length
  refine pushEntropy_eq_of_comp (pw_nonneg Γ)
    (fun t => Ls.map (fun j => (t j).1.1) ++ Ls.map (fun j => (t j).1.2) ++
      Ls.map (fun j => (t j).2.1) ++ Ls.map (fun j => (t j).2.2))
    (fun y => fun j => if j ∈ Ls.toFinset then
      ((((Ls.zip (y.take n)).lookup j).getD 0,
        ((Ls.zip ((y.drop n).take n)).lookup j).getD 0),
       (((Ls.zip ((y.drop (n + n)).take n)).lookup j).getD 0,
        ((Ls.zip (y.drop (n + n + n))).lookup j).getD 0)) else 0) ?_ ?_
  · intro q _
    simp only [List.map_append, List.map_map]
    congr 1; congr 1; congr 1
    all_goals
      refine List.map_congr_left fun j hj => ?_
      simp [hj]
  · intro q _
    funext j
    by_cases hj : j ∈ Ls
    · simp only [List.mem_toFinset, hj, if_true, List.map_map, List.map_append, List.append_assoc]
      have e1 : ∀ (u v w x : List G), u.length = n →
          (u ++ (v ++ (w ++ x))).take n = u := fun u v w x hu => List.take_left' hu
      have e2 : ∀ (u v w x : List G), u.length = n → v.length = n →
          ((u ++ (v ++ (w ++ x))).drop n).take n = v := fun u v w x hu hv => by
        rw [List.drop_left' hu, List.take_left' hv]
      have e3 : ∀ (u v w x : List G), u.length = n → v.length = n → w.length = n →
          ((u ++ (v ++ (w ++ x))).drop (n + n)).take n = w := fun u v w x hu hv hw => by
        rw [← List.drop_drop, List.drop_left' hu, List.drop_left' hv, List.take_left' hw]
      have e4 : ∀ (u v w x : List G), u.length = n → v.length = n → w.length = n →
          (u ++ (v ++ (w ++ x))).drop (n + n + n) = x := fun u v w x hu hv hw => by
        rw [← List.drop_drop, ← List.drop_drop, List.drop_left' hu, List.drop_left' hv,
          List.drop_left' hw]
      rw [e1 _ _ _ _ (by simp [n]), e2 _ _ _ _ (by simp [n]) (by simp [n]),
        e3 _ _ _ _ (by simp [n]) (by simp [n]) (by simp [n]),
        e4 _ _ _ _ (by simp [n]) (by simp [n]) (by simp [n])]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · exact lookup_zip_eq Ls (fun j => form (cv₁ j) q) hj
      · exact lookup_zip_eq Ls (fun j => form (cv₂ j) q) hj
      · exact lookup_zip_eq Ls (fun j => form (cv₃ j) q) hj
      · exact lookup_zip_eq Ls (fun j => form (cv₄ j) q) hj
    · simp [hj]
end SumsDifferences.CoupledForms
