-- Prove2me | solution 1 for GlobalTheory.FibreInt.flatOf_single_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:42.717396+00:00
-- url     : https://prove2.me/submissions/809a29d9-2dcb-45dc-83dc-97c407212893

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivativeStatement
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgePowerEqFactorialDetStatement
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormFibreIntegralEqOne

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
open GlobalTheory GlobalTheory.FibreInt
namespace GlobalTheory.FibreInt
theorem _root_.solution {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    flatOf τ0 (Pi.single i 1) = Sum.elim (0 : Fin g → ℝ) (Pi.single i (1 : ℝ)) := by
  have h1 : (fun k => ((Pi.single i (1 : ℂ) : Fin g → ℂ) k).im) = 0 := by
    ext k; by_cases h : k = i <;> simp [h]
  have h2 : (fun k => ((Pi.single i (1 : ℂ) : Fin g → ℂ) k).re) = Pi.single i (1 : ℝ) := by
    ext k; by_cases h : k = i <;> simp [h]
  simp only [flatOf, h1, h2, Matrix.zero_vecMul, sub_zero]
end GlobalTheory.FibreInt
