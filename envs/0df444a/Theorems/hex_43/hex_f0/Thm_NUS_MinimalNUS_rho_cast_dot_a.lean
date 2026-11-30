-- Prove2me | Theorems.hex_43.hex_f0.Thm_NUS_MinimalNUS_rho_cast_dot_a
-- name    : NUS.MinimalNUS.rho_cast_dot_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:21:36.206365+00:00
-- url     : https://prove2.me/theorems/43f0d743-6f40-57b3-b88a-158d75b36f2d
-- title:
--   Minimal NUS: rho cast dot a
-- statement:
--   Mod `p`, the collision rows are orthogonal to the label vector `a`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L166-L168
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L166-L168

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.rho_cast_dot_a (P : S.Pairing) (t : Sym2 (Fin n)) :
    (fun k => ((S.rho P t k : ℤ) : ZMod p)) ⬝ᵥ (fun i => S.a i) = 0 := by sorry
