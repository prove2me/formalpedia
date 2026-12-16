-- Prove2me | Theorems.hex_1a.hex_c9.Thm_GlobalTheory_TraitLiftGen_isReduced_field_tensor_completion
-- name    : GlobalTheory.TraitLiftGen.isReduced_field_tensor_completion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:52:59.032482+00:00
-- url     : https://prove2.me/theorems/1ac99a00-2859-5157-821e-9f6816375d59
-- title:
--   Trait Lift Gen: is Reduced field tensor completion
-- statement:
--   The Trait Lift Gen construction uses the is Reduced field tensor completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrLiftEtaleStalk.lean#L206-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrLiftEtaleStalk.lean#L206-L225

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionUnramifiedNormal
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_32.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionReducedOfJacobson
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrLiftEtaleStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.TraitLiftGen

theorem GlobalTheory.TraitLiftGen.isReduced_field_tensor_completion (A k : Type) [CommRing A] [IsLocalRing A] [Algebra.EssFiniteType ℤ A]
    [Field k] [Algebra A k] : IsReduced (k ⊗[A] AdicCompletion (maximalIdeal A) A) := by sorry
