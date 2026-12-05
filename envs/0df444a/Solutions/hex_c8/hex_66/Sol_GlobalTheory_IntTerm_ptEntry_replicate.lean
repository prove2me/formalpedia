-- Prove2me | solution 1 for GlobalTheory.IntTerm.ptEntry_replicate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:14.771301+00:00
-- url     : https://prove2.me/submissions/4ed9e152-0491-41c0-a561-d1070153d3da

import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point

variable {E : Type} [Field E]

theorem solution (ζ : E) : ∀ (m i j : ℕ), Formalism.MainNotions.S.ptEntry (List.replicate m ((1 : E), 1) ++ [(ζ, 1)]) i j =
    if i = j then (if i < m then 1 else if i = m then ζ else 0) else 0 := by
  intro m
  induction m with
  | zero =>
    intro i j
    simp only [List.replicate_zero, List.nil_append, Formalism.MainNotions.S.ptEntry]
    split_ifs <;> first | rfl | omega
  | succ m ih =>
    intro i j
    rw [List.replicate_succ, List.cons_append, Formalism.MainNotions.S.ptEntry, ih]
    split_ifs <;> first | rfl | omega
