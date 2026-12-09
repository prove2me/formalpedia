-- Prove2me | solution 1 for StabilizerChromaticChasm.mem_listProd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:48:09.795403+00:00
-- url     : https://prove2.me/submissions/c9d39e01-ecc8-4c99-8426-be9763d57f14

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution {α β : Type} {A : List α} {B : List β} {a : α} {b : β}
    (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ listProd A B := by
  unfold listProd
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
