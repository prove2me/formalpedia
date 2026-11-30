-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_primrec_Q_Xcode_3c52982794e2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:46:25.295132+00:00
-- url     : https://prove2.me/submissions/cff5c5d2-df40-4dd0-81d7-4102dc2d9e95

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}

theorem solution {r : ℕ → ℕ} (hr : Nat.Primrec r) : Nat.Primrec (Q'Xcode r) := by
  have hstep : Nat.Primrec (QstepFn r) :=
    (Uinter_primrec.comp ((Nat.Primrec.left.comp Nat.Primrec.right).pair
      (hr.comp Nat.Primrec.left))).of_eq fun t => by simp [QstepFn]
  exact primrec_foldCode hstep (Nat.Primrec.const 0)
    (Nat.Primrec.const UComputablePresentation.masterIdx) Nat.Primrec.id
