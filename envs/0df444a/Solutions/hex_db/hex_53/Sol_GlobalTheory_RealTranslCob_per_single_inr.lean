-- Prove2me | solution 1 for GlobalTheory.RealTranslCob.per_single_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:42.409793+00:00
-- url     : https://prove2.me/submissions/8c35ea1e-0d27-4415-b5e4-a4491de6927d

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Definitions.hex_bf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleLocalTrivial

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
open GlobalTheory GlobalTheory.RealTranslCob
namespace GlobalTheory.RealTranslCob
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (i : Fin g) :
    per τ (Pi.single (Sum.inr i) (1 : ℝ)) = Pi.single i 1 := by
  ext k
  by_cases h : k = i
  · subst h; simp [per, Matrix.vecMul, dotProduct]
  · simp [per, Matrix.vecMul, dotProduct, h, Pi.single_apply]
end GlobalTheory.RealTranslCob
