-- Prove2me | Theorems.hex_29.hex_e9.Thm_Nikodym_LowerBound_PrivateFamily_filter_anchors_on_line_eq
-- name    : Nikodym.LowerBound.PrivateFamily.filter_anchors_on_line_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:16:43.977052+00:00
-- url     : https://prove2.me/theorems/29e9bbd2-5940-56dc-8278-1017f6866773
-- title:
--   Private Family: filter anchors on line eq
-- statement:
--   Blueprint F05: the anchors of `B₀` lying on the line of `e` form the singleton `{b e}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L203-L209
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/PrivateFamily.lean#L203-L209

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.filter_anchors_on_line_eq (e : E)
    [DecidablePred fun x : Fin d → F ↦ ∃ t : F, x = P.b e + t • P.v e] :
    (P.anchors.filter fun x : Fin d → F ↦ ∃ t : F, x = P.b e + t • P.v e) = {P.b e} := by sorry
