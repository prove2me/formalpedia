-- Prove2me | solution 1 for GlobalTheory.Amp.Cheb.isClosed_GG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:27:02.059468+00:00
-- url     : https://prove2.me/submissions/4e2976a3-a55a-442a-ad4d-edabec3ab104

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengths
import Definitions.hex_ab.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TailMassLeOfMajorantLengthMomentBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Cheb
namespace GlobalTheory.Amp.Cheb
theorem _root_.solution (k r : ℕ) : IsClosed (GG k r) := by
  unfold GG UH
  exact isClosed_eq (by fun_prop) continuous_const
end GlobalTheory.Amp.Cheb
