-- Prove2me | Theorems.hex_27.hex_41.Thm_GroundTheory_Automorphic_ArchWhittaker_star_compr
-- name    : GroundTheory.Automorphic.ArchWhittaker.star_compr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:02.331074+00:00
-- url     : https://prove2.me/theorems/2741a600-281c-5379-accf-3343d5817706
-- title:
--   Arch Whittaker: star compr
-- statement:
--   The Arch Whittaker construction uses the star compr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/MultOne.lean#L207-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/MultOne.lean#L207-L211

import Mathlib
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ComplexConjugate ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.star_compr (j : ℤ) (g : FiltrationCocycleLiftCriterion) : star (compr σ j g) = compr σ j g⁻¹ := by sorry
