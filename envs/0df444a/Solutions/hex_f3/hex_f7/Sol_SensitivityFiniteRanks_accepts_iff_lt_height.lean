-- Prove2me | solution 1 for SensitivityFiniteRanks.accepts_iff_lt_height
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:20:48.541319+00:00
-- url     : https://prove2.me/submissions/80bdcd43-8c47-4e4a-9e7c-b8ca8559dc1d

import Definitions.hex_11.hex_cf.Def_Sensitivity214439_Phase0_Solutions_FiniteRanks
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SensitivityFiniteRanks
end SensitivityFiniteRanks
namespace SensitivityGuardEvents
end SensitivityGuardEvents
namespace SensitivityProfile456
end SensitivityProfile456
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-!
Finite rank states for actual nested Boolean families. Height zero is the
all-false state; height r+1 is exact rank r. This makes every enumerated state
finite without encoding the all-false case by truncated natural subtraction.
-/
open SensitivityFiniteRanks
open scoped Classical
open SensitivityRankedConstruction SensitivityProfile456 SensitivityGuardEvents
set_option autoImplicit false
variable {I Color V S : Type} {L : ℕ}


theorem _root_.solution {row : RowFamily I Color L} (hnested : Nested row)
    (j : Fin L) (x : I → Bool) : accepts row j x ↔ j.val < rankHeight row x  := by
  unfold rankHeight
  rw [Finset.lt_sup_iff]
  constructor
  · intro h
    exact ⟨j, Finset.mem_univ _, by rw [if_pos h]; omega⟩
  · rintro ⟨r, _, h⟩
    split_ifs at h with ha
    · obtain ⟨c, hc⟩ := ha
      exact ⟨c, hnested c j r x (Fin.le_def.2 (by omega)) hc⟩
    · omega


