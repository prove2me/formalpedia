-- Prove2me | Theorems.hex_3b.hex_6b.Thm_GlobalTheory_DblDiag_tens_boxFun
-- name    : GlobalTheory.DblDiag.tens_boxFun
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:53:35.76451+00:00
-- url     : https://prove2.me/theorems/3b6bd71e-ac25-5f53-aa54-367e48f40f2a
-- title:
--   Dbl Diag: tens box Fun
-- statement:
--   The Dbl Diag construction uses the tens box Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGlEmbeddingIntegral.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGlEmbeddingIntegral.lean#L78-L83

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlaceStatement
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_90.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorIsometrySchwartzBruhatStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b9.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingThetaStatement
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2IsometryStatement
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingIntegral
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
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DblDiag
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.DblDiag.tens_boxFun (v : Pl F) {κ κ' : Type} (φ₁ : (κ → Fv F v) → ℂ) (φ₂ : (κ' → Fv F v) → ℂ)
    (r₁ : (κ → AF F) → ℂ) (r₂ : (κ' → AF F) → ℂ) :
    tens (evFin F v) (boxFun φ₁ φ₂) (boxFun r₁ r₂) = boxFun (tens (evFin F v) φ₁ r₁) (tens (evFin F v) φ₂ r₂) := by sorry
