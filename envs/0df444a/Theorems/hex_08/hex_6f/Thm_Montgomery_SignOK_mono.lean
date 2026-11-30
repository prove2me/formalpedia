-- Prove2me | Theorems.hex_08.hex_6f.Thm_Montgomery_SignOK_mono
-- name    : Montgomery.SignOK.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:46:14.985047+00:00
-- url     : https://prove2.me/theorems/086fb8b1-5040-45cc-8071-c1eb3ec89102
-- title:
--   Sign OK: mono
-- statement:
--   Sign compatibility passes from `z'` to `z` when every nonzero `z' u` has the sign of `z u`.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L146-L162
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Split.lean#L146-L162

module
public import Definitions.hex_91.hex_aa.Def_Montgomery_Counting
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Theorems.hex_1e.hex_a7.Thm_Montgomery_Dense_mono

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.SignOK.mono {j : Fin r} {z z' : V → ℝ} (hR : ∀ u, z' u = 0 ∨ 0 < z' u * z u)
    {𝒜 : List ((Fin r → V) × ℝ)} {ℬ : List (V × V × ℝ)} (h : SignOK j z' 𝒜 ℬ) :
    SignOK j z 𝒜 ℬ := by sorry
