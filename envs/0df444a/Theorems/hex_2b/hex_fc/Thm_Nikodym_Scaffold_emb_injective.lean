-- Prove2me | Theorems.hex_2b.hex_fc.Thm_Nikodym_Scaffold_emb_injective
-- name    : Nikodym.Scaffold.emb_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:23.806798+00:00
-- url     : https://prove2.me/theorems/2bfcf5a0-3189-5596-a6b3-9f7b8d570b20
-- title:
--   Scaffold: emb injective
-- statement:
--   Blueprint S02: `emb σ` is injective (joint injectivity of the embeddings).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L277-L290
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L277-L290

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}

theorem Nikodym.Scaffold.emb_injective (h : Scaffold b σ φ K₀ K₁) : Function.Injective (emb σ) := by sorry
