-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.fromRows_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:53.467681+00:00
-- url     : https://prove2.me/submissions/d12b9ad6-7f9a-4c15-bccb-821e2a10ffa4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}
namespace GlobalTheory.SymplecticOrbit
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) :
    (fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ))ᵀ * J (Fin g) ℂ *
      fromRows τ (1 : Matrix (Fin g) (Fin g) ℂ) = τ - τᵀ := by
  rw [transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]
end GlobalTheory.SymplecticOrbit
