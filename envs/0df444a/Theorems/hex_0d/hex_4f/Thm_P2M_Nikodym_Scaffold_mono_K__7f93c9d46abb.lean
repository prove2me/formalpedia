-- Prove2me | Theorems.hex_0d.hex_4f.Thm_P2M_Nikodym_Scaffold_mono_K__7f93c9d46abb
-- name    : P2M_Nikodym_Scaffold_mono_K__7f93c9d46abb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:25:26.389406+00:00
-- url     : https://prove2.me/theorems/0d4f9487-666f-4d72-ad00-9c308e8cf27d
-- title:
--   P2 M Nikodym Scaffold mono K  7f93c9d46abb: P2 M Nikodym Scaffold mono K  7f93c9d46abb
-- statement:
--   Blueprint K06: the basis bound is monotone in `K₀`. Only `basis_bound` mentions `K₀`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean#L28-L35
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Scaffold.lean#L28-L35

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_2e.hex_26.Def_Nikodym_MultiQuadratic_Scaffold
set_option autoImplicit true
open Nikodym
open Finset

theorem P2M_Nikodym_Scaffold_mono_K__7f93c9d46abb {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F]
    [Fintype F] {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ K₀' : ℝ}
    (h : Scaffold b σ φ K₀ K₁) (hle : K₀ ≤ K₀') : Scaffold b σ φ K₀' K₁ := by sorry

alias «Nikodym».«Scaffold».«mono_K₀» := P2M_Nikodym_Scaffold_mono_K__7f93c9d46abb
