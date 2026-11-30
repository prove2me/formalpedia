-- Prove2me | Theorems.hex_38.hex_f7.Thm_GlobalTheory_WeylConjType_transpose_mem_unitary
-- name    : GlobalTheory.WeylConjType.transpose_mem_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:24:03.505029+00:00
-- url     : https://prove2.me/theorems/38f71e0c-33cf-5085-88be-7ae0a2114bd0
-- title:
--   Weyl Conj Type: transpose mem unitary
-- statement:
--   The Weyl Conj Type construction uses the transpose mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjLinearIsometryCompactUnitaryTypeWeylMo.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsConjLinearIsometryCompactUnitaryTypeWeylMo.lean#L33-L41

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorProperties
import Definitions.hex_9b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitaryStatement
import Definitions.hex_ea.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNormStatement
import Definitions.hex_6a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjCoefficientsWeylModuleRowActNormFockStatement
import Definitions.hex_da.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantPosDefFormEqSmulInnerOfIrreducibleStatement
import Definitions.hex_fc.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitaryStatement
import Definitions.hex_04.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearIsometryCompactUnitaryTypeWeylMo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.WeylConjType
open MvPolynomial

theorem GlobalTheory.WeylConjType.transpose_mem_unitary {k : ℕ} {g : Matrix (Fin k) (Fin k) ℂ} (hg : g ∈ unitaryGroup (Fin k) ℂ) :
    gᵀ ∈ unitaryGroup (Fin k) ℂ := by sorry
