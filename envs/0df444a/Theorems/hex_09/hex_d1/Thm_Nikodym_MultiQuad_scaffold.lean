-- Prove2me | Theorems.hex_09.hex_d1.Thm_Nikodym_MultiQuad_scaffold
-- name    : Nikodym.MultiQuad.scaffold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:24:58.866349+00:00
-- url     : https://prove2.me/theorems/09d19d49-4e29-57cd-b1bc-9ad7b7ae9b01
-- title:
--   Multi Quad: scaffold
-- statement:
--   Blueprint K06: the monomials, sign embeddings and reduction map form a scaffold with
--   `K₀ = ∏ⱼ rⱼ` and `K₁ = 1`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean#L53-L69
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean#L53-L69

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
set_option autoImplicit true
open Nikodym Nikodym.MultiQuad
noncomputable section
open Finset
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.scaffold (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k))
    {F : Type*} [Field F] [Fintype F] (hp : (Fintype.card F).Prime)
    (s : Fin m → F) (hs : ∀ j, s j ^ 2 = (r j : F)) :
    Nikodym.Scaffold (monoBasis hr1 hsq hcop) (fun ε : Fin m → ℤˣ ↦ emb r ε) (reduce r s hs)
      (∏ j, (r j : ℝ)) 1 := by sorry
