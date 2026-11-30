-- Prove2me | solution 1 for GlobalTheory.HL.tsum_quot_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:30:00.204793+00:00
-- url     : https://prove2.me/submissions/9b9e43c0-4c2e-4258-a0df-a43ec7b7c453

import Mathlib
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_a2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitMassEqOfFiniteDoubleCosetsStatement
import Definitions.hex_f1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeRelIndexPiUnivEqFinprod
import Definitions.hex_f8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusRestrictedProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HL
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.HL
namespace GlobalTheory.HL
theorem _root_.solution {Y : Type} (r : Y → Y → Prop) (s : Setoid Y) (hr : ∀ a b, r a b ↔ s.r a b)
    (F : Y → ℝ≥0∞) : ∑' o : Quot r, F o.out = ∑' o : Quotient s, F o.out := by
  obtain rfl : r = s.r := by
    funext a b
    exact propext (hr a b)
  rfl
end GlobalTheory.HL
