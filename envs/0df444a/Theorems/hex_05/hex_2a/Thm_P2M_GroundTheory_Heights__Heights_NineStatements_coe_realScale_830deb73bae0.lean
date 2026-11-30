-- Prove2me | Theorems.hex_05.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_coe_realScale_830deb73bae0
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_coe_realScale_830deb73bae0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:12.976922+00:00
-- url     : https://prove2.me/theorems/052a779c-40af-58b8-a9ed-c79934e05528
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements coe real Scale 830deb73bae0: P2 M Ground Theory Heights  Heights Nine Statements coe real Scale 830deb73bae0
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements coe real Scale 830deb73bae0 construction uses the P2 M Ground Theory Heights  Heights Nine Statements coe real Scale 830deb73bae0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L154-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L154-L156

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
variable (V : HermSpace E N) (n : ℕ) (hn : 0 < n)

theorem P2M_GroundTheory_Heights__Heights_NineStatements_coe_realScale_830deb73bae0 (g : RealPts V) :
    ((realScale V n hn g : RealPts (scaleSpace V n hn)) : InfinitePlace E → GL (Fin N) ℂ) = g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«coe_realScale» := P2M_GroundTheory_Heights__Heights_NineStatements_coe_realScale_830deb73bae0
