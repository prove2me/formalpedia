-- Prove2me | solution 1 for GlobalTheory.CMVal.LatLoc.val_nat_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:55:56.187344+00:00
-- url     : https://prove2.me/submissions/bfc80f03-f18d-4a5c-8934-6344652d7536

import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrder
import Definitions.hex_7b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderIffPlacewise
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_f5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLatticeOrderCoprimeIndex
import Theorems.hex_49.hex_d0.Thm_GlobalTheory_CMVal_LatLoc_natCast_coord
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {n : ℕ} {w : HeightOneSpectrum (𝓞 E)} (hw : (n : 𝓞 E) ∉ w.asIdeal) :
    Valued.v ((n : Af E) w) = 1 := by
  have h1 := (w.valuation_eq_one_iff_notMem (K := E)).mpr hw
  have h2 := w.valuedAdicCompletion_eq_valuation' (K := E) ((n : ℕ) : E)
  have h3 : (algebraMap E (w.adicCompletion E)) ((n : ℕ) : E) = ((n : ℕ) : w.adicCompletion E) := map_natCast _ _
  have h4 : (((n : ℕ) : 𝓞 E) : E) = ((n : ℕ) : E) := map_natCast (algebraMap (𝓞 E) E) _
  rw [natCast_coord, ← h3]
  exact h2.trans (h4 ▸ h1)
end GlobalTheory.CMVal.LatLoc
