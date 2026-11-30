-- Prove2me | Theorems.hex_22.hex_99.Thm_Gleason_ext_coe
-- name    : Gleason.ext_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:03:36.084662+00:00
-- url     : https://prove2.me/theorems/2299750c-4eff-4463-b75a-0e34de755e19
-- title:
--   Gleason: ext coe
-- statement:
--   The Gleason construction uses the ext coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L62-L63
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L62-L63

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.ext_coe {x y : EuclideanSpace ℝ (Fin 3)} (h : ⇑x = ⇑y) : x = y := by sorry
