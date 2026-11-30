-- Prove2me | Theorems.hex_0a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_geoNum_span_90ee4b38dd63
-- name    : P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_geoNum_span_90ee4b38dd63
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:34:08.96979+00:00
-- url     : https://prove2.me/theorems/0a2139c2-c2bb-5c80-9ff7-bbc041ae560b
-- title:
--   P2 M Ground Theory Heights  Heights Grassmannian Fibre Degree geo Num span 90ee4b38dd63: P2 M Ground Theory Heights  Heights Grassmannian Fibre Degree geo Num span 90ee4b38dd63
-- statement:
--   The P2 M Ground Theory Heights  Heights Grassmannian Fibre Degree geo Num span 90ee4b38dd63 construction uses the P2 M Ground Theory Heights  Heights Grassmannian Fibre Degree geo Num span 90ee4b38dd63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PGrassFibreDegree.lean#L74-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PGrassFibreDegree.lean#L74-L87

import Mathlib
import Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
import Definitions.hex_27.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassLinesProj
import Definitions.hex_24.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ConservationDegreeFormOfExistence
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_07.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassFibreDegree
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.GrassmannianFibreDegree
variable (n p : ℕ) [Fact p.Prime]

theorem P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_geoNum_span_90ee4b38dd63 :
    geoNum n (Ideal.span {C (p : ℤ)} : Ideal (MRing (plBlocks 1 1 n)))
      (fun _ : Fin n => fun _ : Fin 1 => (1 : ℤ)) = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«GrassmannianFibreDegree».«geoNum_span» := P2M_GroundTheory_Heights__Heights_GrassmannianFibreDegree_geoNum_span_90ee4b38dd63
