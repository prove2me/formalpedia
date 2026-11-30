-- Prove2me | solution 1 for NUS.MinimalNUS.colLat_orth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:22:27.160471+00:00
-- url     : https://prove2.me/submissions/689c6e18-e467-4aba-9843-165b3c9befd3

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Theorems.hex_d8.hex_59.Thm_NUS_MinimalNUS_rho_cast_dot_one
import Theorems.hex_43.hex_f0.Thm_NUS_MinimalNUS_rho_cast_dot_a

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution (P : S.Pairing) {y : Fin n → ℤ} (hy : y ∈ S.colLat P) :
    (modp p y) ⬝ᵥ (fun _ => (1 : ZMod p)) = 0 ∧ (modp p y) ⬝ᵥ (fun i => S.a i) = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, rfl⟩ := hy
    exact ⟨S.rho_cast_dot_one P t, S.rho_cast_dot_a P t⟩
  | zero => simp
  | add u v hu hv hu' hv' =>
    rw [map_add, add_dotProduct, add_dotProduct, hu'.1, hv'.1, hu'.2, hv'.2]
    simp
  | smul c u hu hu' =>
    rw [map_smul, smul_dotProduct, smul_dotProduct, hu'.1, hu'.2]
    simp
end NUS.MinimalNUS
