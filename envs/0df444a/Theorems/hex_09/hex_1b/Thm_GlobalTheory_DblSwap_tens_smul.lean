-- Prove2me | Theorems.hex_09.hex_1b.Thm_GlobalTheory_DblSwap_tens_smul
-- name    : GlobalTheory.DblSwap.tens_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:51:43.444587+00:00
-- url     : https://prove2.me/theorems/091beae8-61ef-5b06-b26e-4289e5b5f4f0
-- title:
--   Dbl Swap: tens smul
-- statement:
--   The Dbl Swap construction uses the tens smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGlEmbeddingTheta.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLocalGlEmbeddingTheta.lean#L113-L115

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryElementActsLocalOperatorAtPlaceStatement
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_99.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIdempotentConjugationSignStatement
import Definitions.hex_28.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeylElementDoubledStatement
import Definitions.hex_08.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearModelLocalGoodPlaceStatement
import Definitions.hex_f3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalGlEmbeddingTheta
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
open GlobalTheory GlobalTheory.DblSwap
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.DblSwap.tens_smul (v : Pl F) {κ : Type} (c : ℂ) (φ : (κ → Fv F v) → ℂ) (r : (κ → AF F) → ℂ) :
    tens (evFin F v) (c • φ) r = c • tens (evFin F v) φ r := by sorry
