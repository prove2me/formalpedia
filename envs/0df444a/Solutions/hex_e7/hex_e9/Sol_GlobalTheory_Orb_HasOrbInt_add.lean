-- Prove2me | solution 1 for GlobalTheory.Orb.HasOrbInt.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:49:02.420243+00:00
-- url     : https://prove2.me/submissions/2fc787cf-9a15-4fad-82eb-4bbb949df277

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add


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
namespace HasOrbInt
theorem _root_.solution (h : HasOrbInt dh γ dt f c) (h' : HasOrbInt dh γ dt f' c') :
    HasOrbInt dh γ dt (f + f') (c + c') :=
  ⟨h.1.add h'.1, (integral_add h.1 h'.1).trans (congrArg₂ (· + ·) h.2 h'.2)⟩
end HasOrbInt
end GlobalTheory.Orb
