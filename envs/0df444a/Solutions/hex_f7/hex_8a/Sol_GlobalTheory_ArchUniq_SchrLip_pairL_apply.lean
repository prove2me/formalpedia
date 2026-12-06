-- Prove2me | solution 1 for GlobalTheory.ArchUniq.SchrLip.pairL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:04.896407+00:00
-- url     : https://prove2.me/submissions/6ef26775-2da6-4ed5-b8b3-6c9a88069f02

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]
namespace GlobalTheory.ArchUniq.SchrLip
theorem _root_.solution {P : V → V → ℝ} (hP : IsPairing P) (b y : V) : pairL hP b y = P y b := rfl
end GlobalTheory.ArchUniq.SchrLip
