-- Prove2me | solution 1 for StabilizerChromaticChasm.disjunctive_indep_proj_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:47:13.632988+00:00
-- url     : https://prove2.me/submissions/704a5eb8-d30d-4937-9695-9ab13fbd9e00

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem solution {α β : Type}
    {EG : α → α → Prop} {EH : β → β → Prop} {I : List (α × β)}
    (hI : IsIndep (DisjAdj EG EH) I) :
    IsIndep EG (I.map Prod.fst) := by
  intro a ha a' ha' hEdge
  rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
  rcases List.mem_map.mp ha' with ⟨q, hq, rfl⟩
  exact hI p hp q hq (Or.inl hEdge)
