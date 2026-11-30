-- Prove2me | solution 2 for Scott1980.Neighborhood.triSys.not_finitelyConsistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:03.712243+00:00
-- url     : https://prove2.me/submissions/7118dea6-3a72-4bfd-9810-dcbce0b536b4

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Theorems.hex_4e.hex_ae.Thm_Scott1980_Neighborhood_triSys_triple_mem
import Theorems.hex_e1.hex_5d.Thm_Scott1980_Neighborhood_triSys_triple_interUpTo_empty

set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.triSys
namespace Scott1980.Neighborhood.triSys
theorem _root_.solution : ¬ triSys.FinitelyConsistent family := by
  intro h
  obtain ⟨Z, hZmem, hZsub⟩ := h 3 triple triple_mem
  have hZne : Z.Nonempty := hZmem
  rw [triple_interUpTo_empty, Set.subset_empty_iff] at hZsub
  rw [hZsub] at hZne
  exact Set.not_nonempty_empty hZne
end Scott1980.Neighborhood.triSys
