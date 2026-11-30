-- Prove2me | solution 1 for GlobalTheory.SmoothConv.continuous_of_smoothInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:14:21.148975+00:00
-- url     : https://prove2.me/submissions/9a627d0f-2b34-4d38-91ea-5bc43e79139e

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_20.hex_61.Thm_GlobalTheory_SmoothConv_isClosedEmbedding_emb
import Theorems.hex_f9.hex_5d.Thm_GlobalTheory_SmoothConv_exists_contDiff_extension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable (I : AutInst)
namespace GlobalTheory.SmoothConv
theorem _root_.solution {a : I.Ginf → ℂ} (ha : SmoothInf I a) : Continuous a := by
  obtain ⟨A, hA, hAa⟩ := exists_contDiff_extension I ha
  have : a = A ∘ emb I := funext fun g => (hAa g).symm
  rw [this]
  exact hA.continuous.comp (isClosedEmbedding_emb I).continuous
end GlobalTheory.SmoothConv
