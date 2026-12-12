-- Prove2me | solution 1 for IndepPolyCollapseCore.chordal_t34_blowup_windows
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:12:47.361868+00:00
-- url     : https://prove2.me/submissions/119f6280-849d-41aa-ba5b-6b33670e8db3

import Definitions.hex_21.hex_ab.Def_IndepPolyCollapseCore_9NX98X

open IndepPolyCollapseCore

theorem solution :
    isUnimodal (polyBlowupClique (polyTkm 3 4) 60) = true ∧
    isUnimodal (polyBlowupClique (polyTkm 3 4) 61) = false ∧
    isUnimodal (polyBlowupClique (polyTkm 3 4) 90) = false ∧
    isUnimodal (polyBlowupClique (polyTkm 3 4) 91) = true :=
  ⟨rfl, rfl, rfl, rfl⟩
