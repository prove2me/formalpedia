-- Prove2me | Theorems.hex_40.hex_10.Thm_P2M_GroundTheory_Heights__Heights_span_monomialValues_zero_6b33dba1caa6
-- name    : P2M_GroundTheory_Heights__Heights_span_monomialValues_zero_6b33dba1caa6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:02:11.31124+00:00
-- url     : https://prove2.me/theorems/40101b8b-e7e4-4cda-a856-a6d8b5df0738
-- title:
--   P2 M Ground Theory Heights  Heights span monomial Values zero 6b33dba1caa6: P2 M Ground Theory Heights  Heights span monomial Values zero 6b33dba1caa6
-- statement:
--   The P2 M Ground Theory Heights  Heights span monomial Values zero 6b33dba1caa6 construction uses the P2 M Ground Theory Heights  Heights span monomial Values zero 6b33dba1caa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/Reading.lean#L355-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/Reading.lean#L355-L358

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_44.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Examples
import Definitions.hex_2c.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightObjects
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable (n)
omit [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_span_monomialValues_zero_6b33dba1caa6 [Fintype ι] {Ω : Type} [Field Ω] (y : Coord n → Ω) :
    Submodule.span ℤ (Set.range fun _ : Fin (0 + 1) ↦ (1 : Ω)) =
      Submodule.span ℤ (monomialValues y 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«span_monomialValues_zero» := P2M_GroundTheory_Heights__Heights_span_monomialValues_zero_6b33dba1caa6
