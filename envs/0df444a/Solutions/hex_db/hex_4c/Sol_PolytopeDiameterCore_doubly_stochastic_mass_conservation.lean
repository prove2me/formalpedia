-- Prove2me | solution 1 for PolytopeDiameterCore.doubly_stochastic_mass_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:02:24.041146+00:00
-- url     : https://prove2.me/submissions/6b5296b3-110c-4710-b6fb-7a04b3ef4be3

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5
import Theorems.hex_2b.hex_f4.Thm_PolytopeDiameterCore_sumFin_const

open PolytopeDiameterCore

theorem solution {n : Nat} (D : Int) (M : Fin n → Fin n → Int)
    (hrow : ∀ i : Fin n, sumFin (fun j => M i j) = D)
    (hcol : ∀ j : Fin n, sumFin (fun i => M i j) = D) :
    sumFin (fun i => sumFin (fun j => M i j)) = (n : Int) * D ∧
    sumFin (fun j => sumFin (fun i => M i j)) = (n : Int) * D := by
  have hr : sumFin (fun i => sumFin (fun j => M i j)) = (n : Int) * D := by
    have h1 : (fun i : Fin n => sumFin (fun j => M i j)) = (fun _ => D) := by funext i; exact hrow i
    rw [h1, sumFin_const]
  have hc : sumFin (fun j => sumFin (fun i => M i j)) = (n : Int) * D := by
    have h1 : (fun j : Fin n => sumFin (fun i => M i j)) = (fun _ => D) := by funext j; exact hcol j
    rw [h1, sumFin_const]
  exact ⟨hr, hc⟩
