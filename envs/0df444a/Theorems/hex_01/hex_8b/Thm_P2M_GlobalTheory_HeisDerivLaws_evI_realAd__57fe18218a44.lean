-- Prove2me | Theorems.hex_01.hex_8b.Thm_P2M_GlobalTheory_HeisDerivLaws_evI_realAd__57fe18218a44
-- name    : P2M_GlobalTheory_HeisDerivLaws_evI_realAd__57fe18218a44
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:47:17.849733+00:00
-- url     : https://prove2.me/theorems/018beadc-70af-59cc-a376-bc36b1393813
-- title:
--   P2 M Global Theory Heis Deriv Laws ev I real Ad  57fe18218a44: P2 M Global Theory Heis Deriv Laws ev I real Ad  57fe18218a44
-- statement:
--   The P2 M Global Theory Heis Deriv Laws ev I real Ad  57fe18218a44 construction uses the P2 M Global Theory Heis Deriv Laws ev I real Ad  57fe18218a44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchHeisenbergDerivativeAdditiveCommutator.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchHeisenbergDerivativeAdditiveCommutator.lean#L16-L17

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_4e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativeAdditiveCommutator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory GlobalTheory.HeisDerivLaws
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem P2M_GlobalTheory_HeisDerivLaws_evI_realAd__57fe18218a44 (r : ℝ) : evI F (realAd F r) = algebraMap ℝ (mixedEmbedding.mixedSpace F) r := by sorry

alias «GlobalTheory».«HeisDerivLaws».«evI_realAd'» := P2M_GlobalTheory_HeisDerivLaws_evI_realAd__57fe18218a44
