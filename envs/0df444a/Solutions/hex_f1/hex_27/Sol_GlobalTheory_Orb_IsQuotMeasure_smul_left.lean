-- Prove2me | solution 1 for GlobalTheory.Orb.IsQuotMeasure.smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:30:45.05276+00:00
-- url     : https://prove2.me/submissions/d9a6d4f2-69bc-4fe4-be20-398c724c0f92

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H : Type} [Group H] [MeasurableSpace H] (T : Subgroup H) (dt : Measure T) (dh : Measure H)
variable {T dt dh}
namespace GlobalTheory.Orb
namespace IsQuotMeasure
theorem _root_.solution {ν : Measure (Quot T)} (h : IsQuotMeasure T dt dh ν) (c : ℝ≥0∞) :
    IsQuotMeasure T dt (c • dh) (c • ν) := fun f hf => by
  rw [lintegral_smul_measure, lintegral_smul_measure, h f hf]
end IsQuotMeasure
end GlobalTheory.Orb
