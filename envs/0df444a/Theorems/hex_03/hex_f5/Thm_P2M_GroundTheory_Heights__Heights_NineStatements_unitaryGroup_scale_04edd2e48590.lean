-- Prove2me | Theorems.hex_03.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_unitaryGroup_scale_04edd2e48590
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_unitaryGroup_scale_04edd2e48590
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:10:14.632947+00:00
-- url     : https://prove2.me/theorems/03f570fa-f425-5594-8aae-8799fd32b61d
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements unitary Group scale 04edd2e48590: P2 M Ground Theory Heights  Heights Nine Statements unitary Group scale 04edd2e48590
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements unitary Group scale 04edd2e48590 construction uses the P2 M Ground Theory Heights  Heights Nine Statements unitary Group scale 04edd2e48590 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L53-L55

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Definitions.hex_b8.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfolding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField MeasureTheory GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open scoped ENNReal Matrix ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_unitaryGroup_scale_04edd2e48590 (V : HermSpace E N) (n : ℕ) (hn : 0 < n) :
    unitaryGroup (scaleSpace V n hn) = unitaryGroup V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«unitaryGroup_scale» := P2M_GroundTheory_Heights__Heights_NineStatements_unitaryGroup_scale_04edd2e48590
