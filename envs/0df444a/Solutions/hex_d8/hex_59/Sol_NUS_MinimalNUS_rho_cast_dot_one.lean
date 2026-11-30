-- Prove2me | solution 1 for NUS.MinimalNUS.rho_cast_dot_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:19:07.997186+00:00
-- url     : https://prove2.me/submissions/bff19b4a-4335-4f2b-b21c-6350160f0d31

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_f7.hex_25.Thm_NUS_MinimalNUS_rho_cast_dot

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution {R : Type*} [CommRing R] (P : S.Pairing) (t : Sym2 (Fin n)) :
    (fun k => ((S.rho P t k : ℤ) : R)) ⬝ᵥ (fun _ => (1 : R)) = 0 := by
  rw [rho_cast_dot]
  have h2 : ∀ z : Sym2 (Fin n), pairSum (fun _ => (1 : R)) z = 2 := by
    intro z
    induction z using Sym2.ind with
    | _ i j => rw [pairSum_mk]; norm_num
  rw [h2, h2, sub_self]
end NUS.MinimalNUS
