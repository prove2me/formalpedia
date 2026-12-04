-- Prove2me | Theorems.hex_43.hex_22.Thm_Tw_exists_int_add_conj_eq_one_of_base_good
-- name    : Tw.exists_int_add_conj_eq_one_of_base_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:50:19.393473+00:00
-- url     : https://prove2.me/theorems/4322898b-bad6-5301-b1dd-b02945355b2a
-- title:
--   Tw: exists int add conj eq one of base good
-- statement:
--   The Tw construction uses the exists int add conj eq one of base good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/ExistsIntAddConjEqOneOfBaseGood.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/ExistsIntAddConjEqOneOfBaseGood.lean#L17-L21

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_63.hex_f1.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsIntAddConjEqOneOfBaseGood
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Tw
open _root_.GlobalTheory

theorem Tw.exists_int_add_conj_eq_one_of_base_good : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E), B.IsGood σ → ∃ θ : 𝓞 E, (θ : E) + σ θ = 1 := by sorry
