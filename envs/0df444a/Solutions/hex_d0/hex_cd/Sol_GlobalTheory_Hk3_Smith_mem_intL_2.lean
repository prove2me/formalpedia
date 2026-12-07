-- Prove2me | solution 2 for GlobalTheory.Hk3.Smith.mem_intL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:08.863484+00:00
-- url     : https://prove2.me/submissions/d375dd05-eb77-44f4-86f3-ed335797fb6b

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution {a : L} : a ∈ Formalism.UG.intL L ↔ Valued.v a ≤ 1 := by 
  exact Iff.rfl
