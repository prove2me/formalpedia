-- Prove2me | solution 1 for ProperEqExtensive.Sec21.U_eq_ip_uvec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:57:28.09693+00:00
-- url     : https://prove2.me/submissions/447e69d5-4553-4d03-9fc7-0b8902126792

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive Classical

theorem U_update_eq_ip' (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.U i (Function.update x i y) = ip (Γ.uvec i x) y := by
  unfold EFG.U EFG.uvec ip
  have hp : ∀ t : EFGTerm Γ.n Γ.T, (∏ j, Function.update x i y j (t.seq j)) =
      y (t.seq i) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j) := by
    intro t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [hp]
  induction Γ.terms with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih]
    have : ∀ σ : Fin (Γ.T i).m,
        (((if decide (t.seq i = σ) = true then t :: L.filter (fun t => decide (t.seq i = σ))
            else L.filter (fun t => decide (t.seq i = σ))).map
          (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum) * y σ =
        (if t.seq i = σ then (t.pay i : ℝ) * (∏ j ∈ Finset.univ.erase i, x j (t.seq j)) * y σ else 0) +
          ((L.filter (fun t => decide (t.seq i = σ))).map
            (fun t => (t.pay i : ℝ) * ∏ j ∈ Finset.univ.erase i, x j (t.seq j))).sum * y σ := by
      intro σ
      by_cases h : t.seq i = σ <;> simp [h, add_mul]
    rw [Finset.sum_congr rfl (fun σ _ => this σ), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    ring


theorem U_eq_ip_uvec' (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.U i (Function.update x i y) = ip (Γ.uvec i x) y ∧ Γ.U i x = ip (Γ.uvec i x) (x i) := by
  refine ⟨U_update_eq_ip' Γ i x y, ?_⟩
  have := U_update_eq_ip' Γ i x (x i)
  rwa [Function.update_eq_self] at this

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.U i (Function.update x i y) = ip (Γ.uvec i x) y ∧ Γ.U i x = ip (Γ.uvec i x) (x i) :=
  ProperEqExtensive.Sec21.U_eq_ip_uvec' Γ i x y
