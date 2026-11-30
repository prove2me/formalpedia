-- Prove2me | solution 1 for ColomboGeneralK2.Odd.tupleVolume_centralSimplex_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:24:59.240556+00:00
-- url     : https://prove2.me/submissions/590d2759-e04d-4a41-b005-42df9e8d7e97

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
import Theorems.hex_e5.hex_07.Thm_ColomboGeneralK2_Odd_isOpen_centralSimplex
import Theorems.hex_f4.hex_95.Thm_ColomboGeneralK2_Odd_centralSimplex_nonempty

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (hm : 0 < m)
    {x : Fin (2 * m) → Real} (hx : StrictMono x) :
    0 < tupleVolume m (centralSimplex x) := by
  change 0 < (Measure.pi fun _ : Fin m ↦ (volume : Measure Real))
    (centralSimplex x)
  rw [← volume_pi]
  exact (isOpen_centralSimplex x).measure_pos volume
    (centralSimplex_nonempty hm hx)
end ColomboGeneralK2.Odd
