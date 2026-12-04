-- Prove2me | Theorems.hex_10.hex_f0.Thm_GlobalTheory_Amp_OpenCellNorm_bigCell_mem_of_weight
-- name    : GlobalTheory.Amp.OpenCellNorm.bigCell_mem_of_weight
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:17:58.531217+00:00
-- url     : https://prove2.me/theorems/10f082e4-295c-5289-a9eb-0b9a156a7b1e
-- title:
--   Open Cell Norm: big Cell mem of weight
-- statement:
--   The Open Cell Norm construction uses the big Cell mem of weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DegreeNearParameterBound.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DegreeNearParameterBound.lean#L34-L46

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_ce.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselGapExistsFunctional
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HcParamSubIntegral
import Definitions.hex_ba.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BigCellMemUnitary
import Definitions.hex_32.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapParamOfIsHCTypeW
import Definitions.hex_e7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalDataBothAmplitudeSidesStatement
import Definitions.hex_bc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformBesselConstantStatement
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselPeriodPositivityStatement
import Definitions.hex_d9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TorusNormaliserBesselStatement
import Definitions.hex_62.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeProportionalStatement
import Definitions.hex_82.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryTorusScaleBesselCharacterStatement
import Definitions.hex_4b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MomentPieriNumericsOfSizeHypsStatement
import Definitions.hex_e6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DegreeNearParameterBound
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.OpenCellNorm

theorem GlobalTheory.Amp.OpenCellNorm.bigCell_mem_of_weight {k r : ℕ} (hk : 2 ≤ k) {z z' : Fin (2 * r + k + 1) → ℂ}
    {μsec : ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hs : IsSection k r z z' μsec) {q : (Fin r → ℂ) × ℂ}
    (hq : bcWeight k r (Tz k r z) (Tz k r z') q ≠ 0) : bigCell k r q.1 (μsec q.2) ∈ UH (Hpk k r) := by sorry
