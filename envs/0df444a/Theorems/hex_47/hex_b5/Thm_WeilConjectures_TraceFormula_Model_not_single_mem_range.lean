-- Prove2me | Theorems.hex_47.hex_b5.Thm_WeilConjectures_TraceFormula_Model_not_single_mem_range
-- name    : WeilConjectures.TraceFormula.Model.not_single_mem_range
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:19.126019+00:00
-- url     : https://prove2.me/theorems/47b59ff6-e4be-5fca-9e41-ea627292f886
-- title:
--   A matrix vanishing modulo l does not hit a standard basis vector
-- statement:
--   Let $\ell$ be a prime, $\nu\ge 0$ and $A$ an $m\times n$ matrix over $\mathbb Z/\ell^{\nu+1}$ whose reduction modulo $\ell$ is zero. Then for every $a$ and every vector $y$, $Ay$ is not the standard basis vector $e_a$.
-- source:
--   Elementary (reduction modulo ℓ); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification

set_option autoImplicit false
open Matrix
open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Minimal
universe u

theorem WeilConjectures.TraceFormula.Model.not_single_mem_range {ℓ : ℕ} [Fact ℓ.Prime] {ν : ℕ} {m n : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod (ℓ ^ (ν + 1)))}
    (hA : A.map (resZ ν) = 0) (a : Fin m) (y : Fin n → ZMod (ℓ ^ (ν + 1))) :
    A *ᵥ y ≠ Pi.single a 1 := by sorry
