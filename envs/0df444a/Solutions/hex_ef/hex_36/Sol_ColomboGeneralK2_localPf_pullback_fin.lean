-- Prove2me | solution 1 for ColomboGeneralK2.localPf_pullback_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:45.201334+00:00
-- url     : https://prove2.me/submissions/27ab165c-36a4-4665-8edd-2d3c2a174083

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Theorems.hex_95.hex_d9.Thm_ColomboGeneralK2_localPf_four
import Theorems.hex_64.hex_7c.Thm_ColomboGeneralK2_pfFour_pullback_fin

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {s : Nat} (Z : Fin s → Fin 4 → Fin 2 → R)
    (w : Fin s → R) :
    localPf (pullbackList Z w (List.ofFn fun t ↦ t)) [0, 1, 2, 3] =
      pairDetSum Z w (List.ofFn fun t ↦ t) := by
  rw [localPf_four, pfFour_pullback_fin]
end ColomboGeneralK2
