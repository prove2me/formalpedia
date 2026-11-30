-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.opn_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:19:34.486617+00:00
-- url     : https://prove2.me/submissions/e7c07ea7-8f4a-40f3-98ef-01af1c6fa5ce

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ opn A := norm_nonneg _
end Formalism.L2.SG.WuDecayPf
