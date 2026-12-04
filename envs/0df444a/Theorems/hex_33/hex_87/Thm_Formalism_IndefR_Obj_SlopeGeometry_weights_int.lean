-- Prove2me | Theorems.hex_33.hex_87.Thm_Formalism_IndefR_Obj_SlopeGeometry_weights_int
-- name    : Formalism.IndefR.Obj.SlopeGeometry.weights_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:04.504528+00:00
-- url     : https://prove2.me/theorems/3387103f-31f8-5738-b44c-efe7d72b9df5
-- title:
--   Slope Geometry: weights int
-- statement:
--   The Slope Geometry construction uses the weights int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L243-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LiftDataTimeEqWeightTime.lean#L243-L272

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Obj Formalism.IndefR.Obj.SlopeGeometry
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef.Tree Formalism.IndefR.Links IxMeans IxMeans.MeansTie IxMeans.MeansTie2
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (conjEmb)
variable (D : D7) (P : SlopeBoundParameters) (i : Fin D.R.m)

theorem Formalism.IndefR.Obj.SlopeGeometry.weights_int (τ : D.what₂.Tau) (n : Fin D.R.r) :
    (∃ z : ℤ, u1R D P i τ n = z) ∧ (∃ z : ℤ, upR D P i τ n = z) ∧ ∃ z : ℤ, uTR D P i τ n = z := by sorry
