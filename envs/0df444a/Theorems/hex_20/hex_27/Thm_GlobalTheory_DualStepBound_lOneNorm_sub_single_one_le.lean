-- Prove2me | Theorems.hex_20.hex_27.Thm_GlobalTheory_DualStepBound_lOneNorm_sub_single_one_le
-- name    : GlobalTheory.DualStepBound.lOneNorm_sub_single_one_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:35:07.075207+00:00
-- url     : https://prove2.me/theorems/20273851-9ebe-502c-9f1d-81eed53732f5
-- title:
--   Dual Step Bound: l One Norm sub single one le
-- statement:
--   The Dual Step Bound construction uses the l One Norm sub single one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupMomentGrowth.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FamilySetupMomentGrowth.lean#L21-L32

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DualTensorBesselMomentStatement
import Definitions.hex_c4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorMomentEstimateStatement
import Definitions.hex_87.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsCoordLeOfLOneNormLe
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_a7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LoweringBound
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_28.hex_61.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FixesWedgeAndForm
import Definitions.hex_79.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRep
import Definitions.hex_d5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilySetupMomentGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.DualStepBound

theorem GlobalTheory.DualStepBound.lOneNorm_sub_single_one_le {n : ℕ} (ν : Fin n → ℤ) (s : Fin n) :
    n1 (ν - Pi.single s 1 : Fin n → ℤ) ≤ n1 ν + 1 := by sorry
