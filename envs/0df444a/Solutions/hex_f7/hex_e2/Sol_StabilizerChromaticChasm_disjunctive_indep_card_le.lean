-- Prove2me | solution 1 for StabilizerChromaticChasm.disjunctive_indep_card_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:48:26.581528+00:00
-- url     : https://prove2.me/submissions/bf8aec40-d88f-4131-a207-bec36d47dcfc

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK
import Theorems.hex_ca.hex_81.Thm_StabilizerChromaticChasm_listProd_length
import Theorems.hex_d1.hex_4a.Thm_StabilizerChromaticChasm_mem_listProd
import Theorems.hex_9f.hex_d0.Thm_StabilizerChromaticChasm_nodup_length_le_of_subset

open StabilizerChromaticChasm

theorem solution {α β : Type} [DecidableEq α] [DecidableEq β]
    {I : List (α × β)} {A : List α} {B : List β}
    (hnd : I.Nodup)
    (hA : ∀ p ∈ I, p.1 ∈ A)
    (hB : ∀ p ∈ I, p.2 ∈ B) :
    I.length ≤ A.length * B.length := by
  have hsub : ∀ p ∈ I, p ∈ listProd A B := by
    intro p hp
    cases p with
    | mk a b => exact mem_listProd (hA (a, b) hp) (hB (a, b) hp)
  have hle := nodup_length_le_of_subset I (listProd A B) hnd hsub
  rwa [listProd_length] at hle
