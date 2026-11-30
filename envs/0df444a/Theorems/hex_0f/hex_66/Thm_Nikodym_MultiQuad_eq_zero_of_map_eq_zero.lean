-- Prove2me | Theorems.hex_0f.hex_66.Thm_Nikodym_MultiQuad_eq_zero_of_map_eq_zero
-- name    : Nikodym.MultiQuad.eq_zero_of_map_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:24:14.225671+00:00
-- url     : https://prove2.me/theorems/0f666f1d-5946-5f89-93e2-3497dec523e1
-- title:
--   Multi Quad: eq zero of map eq zero
-- statement:
--   Blueprint K05: the small-kernel property (the `small_ker` field of the scaffold). If
--   `φ : 𝒪_r →+* F` with `F` a field of prime cardinality, `φ x = 0` and
--   `∏ ε, |σ_ε(x)| < |F|`, then `x = 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L110-L132
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L110-L132

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.eq_zero_of_map_eq_zero (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) {F : Type*} [Field F] [Fintype F]
    (hp : (Fintype.card F).Prime) (φ : Order r →+* F) {x : Order r} (hx : φ x = 0)
    (hsmall : ∏ ε : Fin m → ℤˣ, |emb r ε x| < Fintype.card F) : x = 0 := by sorry
