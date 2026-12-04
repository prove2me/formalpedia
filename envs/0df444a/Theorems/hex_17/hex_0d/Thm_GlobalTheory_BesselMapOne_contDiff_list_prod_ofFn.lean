-- Prove2me | Theorems.hex_17.hex_0d.Thm_GlobalTheory_BesselMapOne_contDiff_list_prod_ofFn
-- name    : GlobalTheory.BesselMapOne.contDiff_list_prod_ofFn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:04.338721+00:00
-- url     : https://prove2.me/theorems/170d7423-95b9-5ad2-b974-5da0c3472d75
-- title:
--   Bessel Map One: cont Diff list prod of Fn
-- statement:
--   The Bessel Map One construction uses the cont Diff list prod of Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFrameTranslatedPerpOfIsFrame.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselFrameTranslatedPerpOfIsFrame.lean#L16-L23

import Mathlib
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BesselFormsTrivialNeBot
import Definitions.hex_a5.hex_a9.Def_Formalism_PeriodIntegrals_BesselMapUniq
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOne
import Definitions.hex_e8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKind
import Definitions.hex_a6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ContDiffOnIffLocalExtension
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.BesselMapOne

theorem GlobalTheory.BesselMapOne.contDiff_list_prod_ofFn {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedRing E]
    [NormedAlgebra ℝ E] {N : ℕ} (g : Fin N → F → E) (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    ContDiff ℝ ∞ fun t => (List.ofFn fun i => g i t).prod := by sorry
