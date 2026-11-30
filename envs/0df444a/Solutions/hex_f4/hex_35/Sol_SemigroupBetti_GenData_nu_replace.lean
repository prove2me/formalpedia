-- Prove2me | solution 1 for SemigroupBetti.GenData.nu_replace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:30:31.331623+00:00
-- url     : https://prove2.me/submissions/fa6e19db-e6d4-46bb-80cd-d9be840c8ec4

module
public import Definitions.hex_3d.hex_80.Def_SemigroupBetti_Defs
public import Definitions.hex_c1.hex_e5.Def_SemigroupBetti_Fiber
public import Theorems.hex_37.hex_65.Thm_SemigroupBetti_GenData_nu_add
public import Theorems.hex_1e.hex_e9.Thm_SemigroupBetti_GenData_nu_sub


set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open Finset
open SemigroupBetti.GenData
variable (G : GenData)
namespace SemigroupBetti.GenData
theorem _root_.solution {u v x : Fin 4 → ℕ} (hux : u ≤ x) (huv : G.nu u = G.nu v) :
    G.nu (x - u + v) = G.nu x := by
  rw [G.nu_add, G.nu_sub hux, huv, add_comm]
end SemigroupBetti.GenData
