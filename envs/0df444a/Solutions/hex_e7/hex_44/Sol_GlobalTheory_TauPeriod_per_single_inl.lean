-- Prove2me | solution 1 for GlobalTheory.TauPeriod.per_single_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:18:01.660122+00:00
-- url     : https://prove2.me/submissions/870a34e0-35a4-4bd2-aef0-7b4feddc8001

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_46.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod
namespace GlobalTheory.TauPeriod
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g) :
    per τ (Pi.single (Sum.inl k) 1) = fun i => τ k i := by
  ext i
  simp [per, vecMul, dotProduct, Pi.single_apply, apply_ite (fun t : ℝ => (t : ℂ)), ite_mul]
end GlobalTheory.TauPeriod
