-- Prove2me | Theorems.hex_01.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_Inter_RMul_proof_2280c4d7c5de
-- name    : P2M_GroundTheory_Heights__Heights_Inter_RMul_proof_2280c4d7c5de
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T16:56:14.45323+00:00
-- url     : https://prove2.me/theorems/01e5d429-349f-5ade-9501-7f9b0c05f428
-- title:
--   P2 M Ground Theory Heights  Heights Inter RMul proof 2280c4d7c5de: P2 M Ground Theory Heights  Heights Inter RMul proof 2280c4d7c5de
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter RMul proof 2280c4d7c5de construction uses the P2 M Ground Theory Heights  Heights Inter RMul proof 2280c4d7c5de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ArIntMul.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ArIntMul.lean#L52-L57

import Mathlib
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_fd.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PConsequences
import Definitions.hex_30.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArIntMul
import Theorems.hex_1f.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionFifth_proof_593927831470
import Theorems.hex_1d.hex_af.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionSecond_proof_8115ad68639e
import Theorems.hex_b0.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Inter_Conservation_proof_64ddc3fb2a9b
import Theorems.hex_49.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_Inter_InductiveIntersectionFormula_proof_1eabbcf8aa5d
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_f8.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Inter_RatR_proof_123a7cd2d031
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_RMul_proof_2280c4d7c5de (hInt : PtsIntegrableStatement) : RMulStatement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«RMul».«proof» := P2M_GroundTheory_Heights__Heights_Inter_RMul_proof_2280c4d7c5de
