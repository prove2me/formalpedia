-- Prove2me | Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono
-- name    : Nikodym.MultiQuad.Admissible.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:58:52.206619+00:00
-- url     : https://prove2.me/theorems/301e4af8-f45b-5109-8ced-4e1e1b3c1dfe
-- title:
--   Admissible: mono
-- statement:
--   Blueprint K01 (auxiliary): admissibility passes to subsets.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L49-L51
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L49-L51

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.Admissible.mono {s t : Finset ℕ} (hts : t ⊆ s) (hs : Admissible s) : Admissible t := by sorry
