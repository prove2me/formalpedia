-- Prove2me | solution 1 for mme_dwz_table2_outer_card_le_fifteen_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-26T18:04:21.886837+00:00
-- url     : https://prove2.me/submissions/e51223f1-69a5-4d4b-aae5-8f8b3ca03cfe

import Mathlib
import Definitions.hex_c2.hex_c8.Def_mme_dwz_table2_integer_counts
import Definitions.hex_63.hex_88.Def_mme_dwz_square_data

set_option autoImplicit false
set_option warningAsError true

theorem solution
    (L m : ℕ) (K : Fin L → Fin 5) :
    Nat.card
        {w : Fin L → Fin 15 //
          (∀ t, MME.DWZSquare.shapeZ (w t) = K t) ∧
          ∀ s, Fintype.card {t : Fin L // w t = s} =
            MME.DWZTable2Counts.component s * m} ≤
      15 ^ L := by
  let Outer :=
    {w : Fin L → Fin 15 //
      (∀ t, MME.DWZSquare.shapeZ (w t) = K t) ∧
      ∀ s, Fintype.card {t : Fin L // w t = s} =
        MME.DWZTable2Counts.component s * m}
  calc
    Nat.card Outer ≤ Nat.card (Fin L → Fin 15) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 15 ^ L := by simp [Nat.card_eq_fintype_card]
