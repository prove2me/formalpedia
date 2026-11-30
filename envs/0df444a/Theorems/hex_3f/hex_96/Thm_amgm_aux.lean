-- Prove2me | Theorems.hex_3f.hex_96.Thm_amgm_aux
-- name    : amgm_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:08.450673+00:00
-- url     : https://prove2.me/theorems/3f962189-c648-56fd-999a-0cfd061b87af
-- title:
--   amgm aux: amgm aux
-- statement:
--   The amgm aux construction uses the amgm aux property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4299-L4304
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4299-L4304

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}

theorem amgm_aux {g h M X Y : ℝ} (hg : 0 < g) :
    -(h ^ 2 * M ^ 2 / (4 * g)) * X ^ 2 ≤ g * Y ^ 2 - h * M * Y * X := by sorry
