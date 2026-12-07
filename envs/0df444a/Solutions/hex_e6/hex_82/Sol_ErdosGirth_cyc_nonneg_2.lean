-- Prove2me | solution 2 for ErdosGirth.cyc_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:02:32.210418+00:00
-- url     : https://prove2.me/submissions/48d69f8c-454d-40e6-82c6-5a88cf80b300

module
public import Mathlib
public import Definitions.hex_38.hex_53.Def_GirthLib_ErdosGirthAux
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosGirth
open Classical
theorem solution {m g : ℕ} (S : Finset (Sym2 (Fin m))) (u : Fin m) : 0 ≤ cyc m g S u := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
