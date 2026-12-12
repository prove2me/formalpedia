-- Prove2me | solution 1 for IsingPottsLadderV4.listSum_flatMap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:43:14.12763+00:00
-- url     : https://prove2.me/submissions/3831f4d6-8c34-403b-bb9a-da09a7ba09e7

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_62.hex_2c.Thm_IsingPottsLadderV4_listSum_append

open IsingPottsLadderV4

theorem solution {α β : Type} (f : β → Int) (g : α → List β) (xs : List α) :
    listSum f (xs.flatMap g) = listSum (fun x => listSum f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, listSum_append, listSum, ih]
