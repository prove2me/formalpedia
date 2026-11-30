-- Prove2me | solution 1 for ColomboGeneralK2.Odd.grouped_half_gap
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T01:18:17.94615+00:00
-- url     : https://prove2.me/submissions/5ff784be-6180-4722-ba4c-20ec1352bf3a

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section

theorem solution {m : Nat} (hm : 0 < m)
    {x : Fin (2 * m) → Real} (hx : StrictMono x) :
    x (groupedColumnEquiv m (Sum.inl (lastIndex hm))) <
      x (groupedColumnEquiv m (Sum.inr (firstIndex hm))) := by
  apply hx
  rw [Fin.lt_def]
  simp [groupedColumnEquiv, lastIndex, firstIndex]
  omega
