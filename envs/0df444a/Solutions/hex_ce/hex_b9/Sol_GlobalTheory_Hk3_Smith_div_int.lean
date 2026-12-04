-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.div_int
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:04:33.336022+00:00
-- url     : https://prove2.me/submissions/cd8f5360-c3c9-41e6-aeca-8fa904ca6ab7

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Theorems.hex_d0.hex_cd.Thm_GlobalTheory_Hk3_Smith_mem_intL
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
theorem solution {a p : L} (hp : p ≠ 0) (h : Valued.v a ≤ Valued.v p) : a / p ∈ Formalism.UG.intL L := by
  rw [mem_intL, map_div₀]
  have : 0 < Valued.v p := (Valuation.pos_iff _).2 hp
  exact (div_le_one₀ this).2 h
