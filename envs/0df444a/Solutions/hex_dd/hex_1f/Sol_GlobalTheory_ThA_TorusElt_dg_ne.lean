-- Prove2me | solution 1 for GlobalTheory.ThA.TorusElt.dg_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:17:54.176608+00:00
-- url     : https://prove2.me/submissions/95170aa9-e331-44d2-9514-90d592bc321b

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_74.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTorusElementProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusElt
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
noncomputable section
variable {k r : ℕ} {α : ℂ}
namespace GlobalTheory.ThA.TorusElt
theorem _root_.solution (hα : α ≠ 0) (i : Fin (2 * r + k + 1)) : dg k r α i ≠ 0 := by
  unfold dg
  split_ifs
  · exact pow_ne_zero _ hα
  · exact one_ne_zero
  · exact inv_ne_zero (pow_ne_zero _ (star_ne_zero.mpr hα))
end GlobalTheory.ThA.TorusElt
