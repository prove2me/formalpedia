-- Prove2me | Theorems.hex_04.hex_24.Thm_P2M_GlobalTheory_QSA_DivAssembly_rat_mul__6e6377266971
-- name    : P2M_GlobalTheory_QSA_DivAssembly_rat_mul__6e6377266971
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:15:59.682333+00:00
-- url     : https://prove2.me/theorems/0424bbaa-8a53-5713-9316-0396d4a53440
-- title:
--   P2 M Global Theory QSA Div Assembly rat mul  6e6377266971: P2 M Global Theory QSA Div Assembly rat mul  6e6377266971
-- statement:
--   The P2 M Global Theory QSA Div Assembly rat mul  6e6377266971 construction uses the P2 M Global Theory QSA Div Assembly rat mul  6e6377266971 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationNormOneDivisionQuaternion.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationNormOneDivisionQuaternion.lean#L72-L73

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_9f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FujisakiDivisionQuaternionAlgebraModCentreStatement
import Definitions.hex_64.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureNormOneProductsSubgroupPropertiesStatement
import Definitions.hex_6d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseConjMemClosureOfIsCompactStatement
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneQuaternionNearConjRationalTimesSupportedStatement
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionAlgebraTopologicalRingStatement
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlacesIdempotentNearOneAdelesStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureRationalNormOneOfIdempotentConjStatement
import Definitions.hex_37.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneDivisionQuaternion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.DivAssembly
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_QSA_DivAssembly_rat_mul__6e6377266971 {a b : F} (x y : ℍ[F, a, b]) : rat (x * y) = rat x * rat y := by sorry

alias «GlobalTheory».«QSA».«DivAssembly».«rat_mul'» := P2M_GlobalTheory_QSA_DivAssembly_rat_mul__6e6377266971
