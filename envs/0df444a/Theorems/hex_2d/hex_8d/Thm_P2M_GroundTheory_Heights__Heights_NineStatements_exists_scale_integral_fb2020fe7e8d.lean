-- Prove2me | Theorems.hex_2d.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_exists_scale_integral_fb2020fe7e8d
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_exists_scale_integral_fb2020fe7e8d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:11:46.069492+00:00
-- url     : https://prove2.me/theorems/2d8d1b30-a040-40b4-bba3-f44d95d7dac2
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements exists scale integral fb2020fe7e8d: P2 M Ground Theory Heights  Heights Nine Statements exists scale integral fb2020fe7e8d
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements exists scale integral fb2020fe7e8d construction uses the P2 M Ground Theory Heights  Heights Nine Statements exists scale integral fb2020fe7e8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L98-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfolding.lean#L98-L138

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

theorem P2M_GroundTheory_Heights__Heights_NineStatements_exists_scale_integral_fb2020fe7e8d (V : HermSpace E N) (L : Submodule (𝓞 E) (Fin N → E)) (hL : IsLattice L) :
    ∃ (n : ℕ) (hn : 0 < n), ∀ x ∈ L, ∀ y ∈ L, IsIntegral ℤ ((scaleSpace V n hn).h x y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«exists_scale_integral» := P2M_GroundTheory_Heights__Heights_NineStatements_exists_scale_integral_fb2020fe7e8d
