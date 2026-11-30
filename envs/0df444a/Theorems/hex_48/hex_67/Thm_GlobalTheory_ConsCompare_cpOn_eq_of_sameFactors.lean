-- Prove2me | Theorems.hex_48.hex_67.Thm_GlobalTheory_ConsCompare_cpOn_eq_of_sameFactors
-- name    : GlobalTheory.ConsCompare.cpOn_eq_of_sameFactors
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:51:06.623097+00:00
-- url     : https://prove2.me/theorems/4867a0d7-396b-4caf-b137-c546b6602d2f
-- title:
--   Cons Compare: cp On eq of same Factors
-- statement:
--   The Cons Compare construction uses the cp On eq of same Factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLengthOfFiniteDimensional.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteLengthOfFiniteDimensional.lean#L62-L67

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_e4.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsLocalHomAndIsAdicCompleteOfFiniteDvr
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
import Definitions.hex_b3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSSRepMapOfAbsIrrDistinct
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepresentationDensityOfIsInternalConstituent
import Definitions.hex_23.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionBaseChange
import Definitions.hex_56.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamily
import Definitions.hex_80.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRankMapField
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentRankConstOfCharpolyInLocalFunctions
import Definitions.hex_41.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankIdempotentBlockCharPolyOfProjection
import Definitions.hex_58.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetPencilMemHeckeAlgebra
import Definitions.hex_6d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockCharPolyEqCharpolyImage
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducible
import Definitions.hex_ea.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteIrreducibilitySpan
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare
open GlobalTheory.AdmLoc
variable {k A : Type} [Field k] [Ring A] [Algebra k A]

theorem GlobalTheory.ConsCompare.cpOn_eq_of_sameFactors (a : A) {M M' : Type} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [FiniteDimensional k M] [AddCommGroup M'] [Module k M'] [Module A M']
    [IsScalarTower k A M'] [FiniteDimensional k M'] (h : SameFactors A M M') : cpOn k a M = cpOn k a M' := by sorry
