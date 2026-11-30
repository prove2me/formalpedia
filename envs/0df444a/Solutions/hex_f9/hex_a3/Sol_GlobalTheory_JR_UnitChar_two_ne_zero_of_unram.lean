-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.two_ne_zero_of_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:57:27.280513+00:00
-- url     : https://prove2.me/submissions/8d715321-a5f3-49eb-9034-141269ff5cf4

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution {F : Type} [NontriviallyNormedField F] [NormedAlgebra F E] [hU : Unram F E] :
    (2 : E) ≠ 0 := by
  haveI : CharZero F := hU.charZero
  intro h
  apply (two_ne_zero : (2 : F) ≠ 0)
  apply (algebraMap F E).injective
  rw [map_ofNat, map_zero]; exact h
end GlobalTheory.JR.UnitChar
