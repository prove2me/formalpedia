-- Prove2me | solution 1 for GlobalTheory.Orb.orbInt_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:11:42.275107+00:00
-- url     : https://prove2.me/submissions/896de839-fa24-45df-bd6e-2f3e49c0cdba

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas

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
variable {H : Type} [Group H]
variable [MeasurableSpace H]
variable {dh : Measure H} {γ : H} {dt : Measure (cent γ)} {f f' : H → ℂ} {c c' : ℂ}
namespace GlobalTheory.Orb
theorem _root_.solution : orbInt dh γ dt f = ∫ q, f (q.out⁻¹ * γ * q.out) ∂quotMeas (cent γ) dt dh := rfl
end GlobalTheory.Orb
