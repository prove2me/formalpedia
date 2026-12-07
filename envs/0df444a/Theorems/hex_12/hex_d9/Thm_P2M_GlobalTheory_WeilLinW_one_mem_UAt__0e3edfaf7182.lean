-- Prove2me | Theorems.hex_12.hex_d9.Thm_P2M_GlobalTheory_WeilLinW_one_mem_UAt__0e3edfaf7182
-- name    : P2M_GlobalTheory_WeilLinW_one_mem_UAt__0e3edfaf7182
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:16:35.297915+00:00
-- url     : https://prove2.me/theorems/12d95432-a11d-5889-bac8-3bc025644132
-- title:
--   P2 M Global Theory Weil Lin W one mem UAt  0e3edfaf7182: P2 M Global Theory Weil Lin W one mem UAt  0e3edfaf7182
-- statement:
--   The P2 M Global Theory Weil Lin W one mem UAt  0e3edfaf7182 construction uses the P2 M Global Theory Weil Lin W one mem UAt  0e3edfaf7182 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalDeterminedByUnramified.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalDeterminedByUnramified.lean#L25-L28

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_06.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupSurjectsGeneralLinearRightStatement
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDeterminantOpenImageStatement
import Definitions.hex_9b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalUnitaryActionPreservesStatement
import Definitions.hex_ca.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLinearWittModelNonvanishingStatement
import Definitions.hex_06.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqRightTranslateStatement
import Definitions.hex_47.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqSchwartzPosFiniteStatement
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationOneUnitsNhdsStatement
import Definitions.hex_97.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAddHaarMatrixSpaceStatement
import Definitions.hex_85.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalDeterminedByUnramified
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open MeasureTheory Topology
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilLinW

theorem P2M_GlobalTheory_WeilLinW_one_mem_UAt__0e3edfaf7182 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    (Y : Spc F E n) {R : Type} [Zero R] (ev : AF F → R) : (1 : UA σ Y.J) ∈ UAt σ Y ev := by sorry

alias «GlobalTheory».«WeilLinW».«one_mem_UAt'» := P2M_GlobalTheory_WeilLinW_one_mem_UAt__0e3edfaf7182
