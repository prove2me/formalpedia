-- Prove2me | Theorems.hex_36.hex_28.Thm_SZ_gVal_ne_zero
-- name    : SZ.gVal_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:16:58.812822+00:00
-- url     : https://prove2.me/theorems/36287754-bf29-4782-b97f-c16f87429a9d
-- title:
--   SZ: g Val ne zero
-- statement:
--   The SZ construction uses the g Val ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/CoverTree.lean#L216-L217
-- source:
--   https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/CoverTree.lean#L216-L217

import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Continuum
import Definitions.hex_cf.hex_c5.Def_SZ_CoverTree
set_option autoImplicit false
open SZ
open Filter Topology

theorem SZ.gVal_ne_zero {s : ℤ × ℤ} (h : GStart s) (k : ℕ) : valS (gState s k) ≠ 0 := by sorry
