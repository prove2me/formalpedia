-- Prove2me | Theorems.hex_0f.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Inter_charZero_of_isArithVar_baseIdeal_1ff4835e7159
-- name    : P2M_GroundTheory_Heights__Heights_Inter_charZero_of_isArithVar_baseIdeal_1ff4835e7159
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:00:49.739202+00:00
-- url     : https://prove2.me/theorems/0f66d8cf-292c-50d9-a1ad-1a840d4d0c44
-- title:
--   P2 M Ground Theory Heights  Heights Inter char Zero of is Arith Var base Ideal 1ff4835e7159: P2 M Ground Theory Heights  Heights Inter char Zero of is Arith Var base Ideal 1ff4835e7159
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter char Zero of is Arith Var base Ideal 1ff4835e7159 construction uses the P2 M Ground Theory Heights  Heights Inter char Zero of is Arith Var base Ideal 1ff4835e7159 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PWWArithVar.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PWWArithVar.lean#L16-L23

import Mathlib
import Definitions.hex_bb.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StBaseRatioBasis
import Definitions.hex_09.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StChartDetRatio
import Definitions.hex_56.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StChartDualRational
import Definitions.hex_57.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StWWRatioBasis
import Definitions.hex_e9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StDiagRatioBasis
import Definitions.hex_30.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_Assembly
import Definitions.hex_b4.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PWWArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Inter_charZero_of_isArithVar_baseIdeal_1ff4835e7159 {Ω : Type} [Field Ω] {ι : Type} [Fintype ι] {x : ι → Ω} {D : ℕ}
    (h : IsArithVar (T.baseIdeal x) D) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«charZero_of_isArithVar_baseIdeal» := P2M_GroundTheory_Heights__Heights_Inter_charZero_of_isArithVar_baseIdeal_1ff4835e7159
