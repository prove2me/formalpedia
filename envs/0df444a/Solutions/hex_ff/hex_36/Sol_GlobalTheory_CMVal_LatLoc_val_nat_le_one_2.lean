-- Prove2me | solution 2 for GlobalTheory.CMVal.LatLoc.val_nat_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T17:13:04.35265+00:00
-- url     : https://prove2.me/submissions/37369800-0d28-40cf-8b0b-7f81312ca068

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrder
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_f5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndex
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

theorem solution (n : ℕ) (w : HeightOneSpectrum (𝓞 E)) : Valued.v ((n : Af E) w) ≤ 1 := by
  have e : ((n : Af E)) w = (n : w.adicCompletion E) := by
    induction n with
    | zero => rfl
    | succ k ih => push_cast; rw [← ih]; rfl
  rw [e]
  exact (natCast_mem (w.adicCompletionIntegers E) n : _)

