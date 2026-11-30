-- Prove2me | solution 1 for GlobalTheory.GaugeEx.mem_latV_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:13:37.011003+00:00
-- url     : https://prove2.me/submissions/f7d672a6-2250-4466-b238-2a9c412001e2

import Mathlib
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_58.hex_23.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCompactOpenUnitsSubgroupContinuousSqrt
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace GlobalTheory.GaugeEx
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {M n : ℕ} (Y : Fin n → Fin M → Fv F v ⊗[F] E) :
    Y ∈ latV b v ↔ ∀ a i, Y a i ∈ intV b v := Iff.rfl
end GlobalTheory.GaugeEx
