-- Prove2me | solution 2 for SemigroupBetti.GenData.mem_toricKer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:07.570575+00:00
-- url     : https://prove2.me/submissions/afd4acf9-e52f-4628-8290-07f21ed0b55d

module
public import Definitions.hex_c1.hex_e5.Def_SemigroupBetti_Fiber
public import Definitions.hex_2e.hex_f2.Def_SemigroupBetti_Bridge
set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open Finset MvPolynomial
open SemigroupBetti.GenData
variable (G : GenData) (K : Type*) [Field K]
theorem solution {f : MvPolynomial (Fin 4) K} : f ∈ G.toricKer K ↔ toricMap K G.n f = 0 := by 
  exact Iff.rfl
