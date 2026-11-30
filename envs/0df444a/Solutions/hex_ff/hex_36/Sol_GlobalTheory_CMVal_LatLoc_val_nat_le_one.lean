-- Prove2me | solution 1 for GlobalTheory.CMVal.LatLoc.val_nat_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:21.091771+00:00
-- url     : https://prove2.me/submissions/d3cff0ef-392c-4e12-9631-0fef8cee2d78

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrder
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_f5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndex
import Theorems.hex_0d.hex_28.Thm_GlobalTheory_CMVal_Euler_val_iota_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex GlobalTheory.CMVal.Euler
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatLoc
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.LatLoc
theorem _root_.solution (n : ℕ) (w : HeightOneSpectrum (𝓞 E)) : Valued.v ((n : Af E) w) ≤ 1 := by
  have h : (n : Af E) = iota ((n : ℕ) : OF E) := by rw [iota, map_natCast, map_natCast]
  rw [h]; exact val_iota_le_one w _
end GlobalTheory.CMVal.LatLoc
