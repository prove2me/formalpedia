-- Prove2me | Theorems.hex_0c.hex_2c.Thm_GlobalTheory_Dec_GelfAd_rightEnd_apply
-- name    : GlobalTheory.Dec.GelfAd.rightEnd_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:27:58.563305+00:00
-- url     : https://prove2.me/theorems/0c2c3511-f24c-5233-b8e6-cae78bc976a4
-- title:
--   Gelf Ad: right End apply
-- statement:
--   The Gelf Ad construction uses the right End apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandInvariantCommRightTranslation.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GelfandInvariantCommRightTranslation.lean#L176-L180

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_0e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceTransposePow
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.GelfAd
variable {n : ℕ}
open GlobalTheory.CapelliCentral

theorem GlobalTheory.Dec.GelfAd.rightEnd_apply {ε : Fin n → Bool} {k : Matrix (Fin n) (Fin n) ℂ} (hk : inUJ ε k)
    (F : smoothSpace ε ℂ) {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    (rightEnd hk F).1 g = F.1 (g * k) := by sorry
