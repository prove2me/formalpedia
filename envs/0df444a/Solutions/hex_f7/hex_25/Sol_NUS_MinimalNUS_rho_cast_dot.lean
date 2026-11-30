-- Prove2me | solution 1 for NUS.MinimalNUS.rho_cast_dot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:16:06.584466+00:00
-- url     : https://prove2.me/submissions/80fdabc2-6dcf-40a2-89c8-86348f59c56b

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_8e.hex_29.Thm_NUS_uvec_cast_dot

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution {R : Type*} [CommRing R] (P : S.Pairing) (t : Sym2 (Fin n))
    (x : Fin n → R) :
    (fun k => ((S.rho P t k : ℤ) : R)) ⬝ᵥ x = pairSum x t - pairSum x (P.μ t) := by
  have hfun : (fun k => ((S.rho P t k : ℤ) : R)) =
      (fun k => ((uvec t k : ℤ) : R)) - fun k => ((uvec (P.μ t) k : ℤ) : R) := by
    funext k
    simp [rho]
  rw [hfun, sub_dotProduct, uvec_cast_dot, uvec_cast_dot]
end NUS.MinimalNUS
