-- Prove2me | solution 1 for AirrOpenPG32CompBondage.pg32_comp_minus_v0_gamma_le_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-14T06:18:17.404187+00:00
-- url     : https://prove2.me/submissions/9977349e-c5eb-45b1-8800-8f129b8f76ed

import Definitions.hex_01.hex_dc.Def_AirrOpenPG32CompBondage

open AirrOpenPG32CompBondage

theorem solution :
    let p0 : Fin 15 := ⟨0, by decide⟩
    let A : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩]
    let B : List (Fin 15) := [⟨3, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩]
    A.length + B.length = 5 ∧
    ((List.finRange 15).all fun p => p == p0 || A.any (fun a => a == p) || B.any (fun h => pg32Comp p h)) = true ∧
    ((List.finRange 15).all fun h => B.any (fun b => b == h) || A.any (fun p => pg32Comp p h)) = true := by
  decide
