-- Prove2me | solution 1 for Formalism.IndefR.Obj.SlopeGeometry.uTR_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:10.063574+00:00
-- url     : https://prove2.me/submissions/a4443f41-9df5-455a-8351-0ca93461c556

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_3b.hex_e2.Thm_IxMeans_MeansTie_anchored_gap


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
namespace Formalism.IndefR.Obj.SlopeGeometry
theorem _root_.solution (τ : D.what₂.Tau) (k : ℕ) (h : k + 1 < D.R.r) :
    uTR D P i τ ⟨k, by omega⟩ - uTR D P i τ ⟨k + 1, h⟩ =
      uMinus D.R.r (pp D i) (c0n D i) (uR D i τ) ⟨k, by omega⟩ - uMinus D.R.r (pp D i) (c0n D i) (uR D i τ) ⟨k + 1, h⟩ := by
  have h1 : u1R D P i τ ⟨k, by omega⟩ - u1R D P i τ ⟨k + 1, h⟩ =
      firstVectorGaps D.R.r (pp D i) (Tn D P) (Dn D) (c0n D i) (uR D i τ) k := anchored_gap _ _ _ h
  have h2 := anchored_gap (N := D.R.r) (fun k => gap (fun n => uMinus D.R.r (pp D i) (c0n D i) (uR D i τ) n -
    MeansTie.kap D.R.r (pp D i) n) k - ((Tn D P : ℝ) + Dn D + 1) *
      firstVectorGaps D.R.r (pp D i) (Tn D P) (Dn D) (c0n D i) (uR D i τ) k) (anc D) k h
  have h3 : gap (fun n => uMinus D.R.r (pp D i) (c0n D i) (uR D i τ) n - MeansTie.kap D.R.r (pp D i) n) k =
      (uMinus D.R.r (pp D i) (c0n D i) (uR D i τ) ⟨k, by omega⟩ - MeansTie.kap D.R.r (pp D i) ⟨k, by omega⟩) -
        (uMinus D.R.r (pp D i) (c0n D i) (uR D i τ) ⟨k + 1, h⟩ - MeansTie.kap D.R.r (pp D i) ⟨k + 1, h⟩) := by
    unfold gap; rw [dif_pos h]
  change remR D P i τ ⟨k, _⟩ - remR D P i τ ⟨k + 1, h⟩ = gap _ k - _ at h2
  rw [h3] at h2
  unfold uTR
  linear_combination h2 + ((Tn D P : ℝ) + Dn D + 1) * h1
end Formalism.IndefR.Obj.SlopeGeometry
