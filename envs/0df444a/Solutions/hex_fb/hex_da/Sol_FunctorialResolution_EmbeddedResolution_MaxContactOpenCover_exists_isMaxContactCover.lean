-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MaxContactOpenCover.exists_isMaxContactCover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:34:38.221485+00:00
-- url     : https://prove2.me/submissions/e68abf73-646e-4a55-bf10-c292ca8b8e27

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_be.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleChartExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_0f.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_DisjointUnionOfOpens
import Definitions.hex_a0.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactCoordinate
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_50.hex_72.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_FiniteKrullDim
import Definitions.hex_8f.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_TunedMarkedBlowupSeq
import Definitions.hex_47.hex_24.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_CoverMapSurjective
import Definitions.hex_6e.hex_4c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometryHypotheses
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_87.hex_45.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_EtaleCoordinates
import Definitions.hex_47.hex_94.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_FormallyEtaleCoordinates
import Definitions.hex_c4.hex_9e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_JacobianCriterion
import Definitions.hex_14.hex_fc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_LocalParameters
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_a7.hex_be.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_KrullDimClosedSubset
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_6d.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothRegular
import Definitions.hex_48.hex_ae.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BlowupSeqComparison
import Definitions.hex_9f.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCover
import Theorems.hex_08.hex_88.Thm_FunctorialResolution_EmbeddedResolution_exists_etaleChart_le
import Theorems.hex_15.hex_48.Thm_FunctorialResolution_EmbeddedResolution_exists_isMaxContactCoord
import Theorems.hex_19.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_isClosed_orderAtLeastLocus
import Theorems.hex_d9.hex_19.Thm_FunctorialResolution_EmbeddedResolution_mem_orderAtLeastLocus_iff
import Theorems.hex_c9.hex_39.Thm_FunctorialResolution_EmbeddedResolution_one_le_tuningExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace MaxContactOpenCover
private theorem compactSpace_of_quasiCompact_toSpec {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) (hf : AlgebraicGeometry.QuasiCompact f) : CompactSpace ↥X := by
  have := hf
  exact QuasiCompact.compactSpace_of_compactSpace f
private theorem exists_affineOpen_maxContactCoord_or_disjoint_locus (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible)
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap]
    (h : ∀ x : ↥T.scheme,
      orderAt (MaxContactCoverData.balancedTunedIdeal T hv) x ≤ ((MaxContactCoverData.tunedMult T : ℕ) : ℕ∞))
    (x : ↥T.scheme) :
    ∃ (V : T.scheme.Opens) (J : (V : Scheme.{u}).IdealSheafData),
      x ∈ V ∧ AlgebraicGeometry.IsAffineOpen V ∧
        ((Disjoint (orderAtLeastLocus (MaxContactCoverData.balancedTunedIdeal T hv) (MaxContactCoverData.tunedMult T))
              (V : Set ↥T.scheme) ∧ J = ⊤) ∨
          ∃ (n : ℕ) (c : EtaleChart T.structMap V n) (j : Fin n),
            J = c.coordIdeal {j} ∧
              MaxContactReduction.IsMaxContactCoord T.base T.structMap
                (MaxContactCoverData.balancedTunedIdeal T hv) (MaxContactCoverData.tunedMult T) c j) := by
  classical
  have := hv.charZero
  have := hv.smooth
  have hm : 1 ≤ MaxContactCoverData.tunedMult T := one_le_tuningExponent T.mult
  by_cases hx : x ∈ orderAtLeastLocus (MaxContactCoverData.balancedTunedIdeal T hv) (MaxContactCoverData.tunedMult T)
  · have hord : orderAt (MaxContactCoverData.balancedTunedIdeal T hv) x
        = ((MaxContactCoverData.tunedMult T : ℕ) : ℕ∞) :=
      le_antisymm (h x) ((mem_orderAtLeastLocus_iff _ _ _).1 hx)
    obtain ⟨V, hVaff, hxV, n, c, j, hmc, -⟩ :=
      exists_isMaxContactCoord T.base T.structMap (MaxContactCoverData.balancedTunedIdeal T hv) hm x hord
    exact ⟨V, c.coordIdeal {j}, hxV, hVaff, Or.inr ⟨n, c, j, rfl, hmc⟩⟩
  · have hcl : IsClosed
        (orderAtLeastLocus (MaxContactCoverData.balancedTunedIdeal T hv) (MaxContactCoverData.tunedMult T)) :=
      isClosed_orderAtLeastLocus T.base T.structMap _ _
    obtain ⟨V, n, hxV, hVW, hVaff, -⟩ :=
      exists_etaleChart_le T.structMap x
        ⟨(orderAtLeastLocus (MaxContactCoverData.balancedTunedIdeal T hv) (MaxContactCoverData.tunedMult T))ᶜ,
          hcl.isOpen_compl⟩ hx
    refine ⟨V, ⊤, hxV, hVaff, Or.inl ⟨?_, rfl⟩⟩
    refine Set.disjoint_left.2 ?_
    intro y hyS hyV
    exact (hVW hyV) hyS
end MaxContactOpenCover
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MaxContactOpenCover
namespace FunctorialResolution.EmbeddedResolution.MaxContactOpenCover
theorem _root_.solution (T : MarkedIdealWithBoundary.{u}) (hv : T.IsAdmissible)
    (h : ∀ x : ↥T.scheme,
      orderAt (MaxContactCoverData.balancedTunedIdeal T hv) x ≤ ((MaxContactCoverData.tunedMult T : ℕ) : ℕ∞)) :
    ∃ D : MaxContactReduction.FiniteOpenCoverWithIdeals T,
      MaxContactReduction.IsMaxContactCover T D hv.locallyOfFiniteType (MaxContactCoverData.balancedTunedIdeal T hv)
        (MaxContactCoverData.tunedMult T) := by
  classical
  have := hv.locallyOfFiniteType
  have : CompactSpace ↥T.scheme := compactSpace_of_quasiCompact_toSpec T.structMap hv.quasiCompact
  choose V J hxV hVaff hdich using exists_affineOpen_maxContactCoord_or_disjoint_locus T hv h
  have hcover : (Set.univ : Set ↥T.scheme) ⊆
      ⋃ x : ↥T.scheme, ((V x : T.scheme.Opens) : Set ↥T.scheme) := by
    intro y _
    exact Set.mem_iUnion.2 ⟨y, hxV y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : ↥T.scheme => ((V x : T.scheme.Opens) : Set ↥T.scheme))
    (fun x => (V x).isOpen) hcover
  refine ⟨{ idx := {y : ↥T.scheme // y ∈ t},
            finiteIdx := inferInstance,
            opens := fun i => V i.1,
            localIdeal := fun i => J i.1 }, ?_, ?_, ?_⟩
  · refine le_antisymm le_top ?_
    intro y _
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  · exact fun i => hVaff i.1
  · exact fun i => hdich i.1
end FunctorialResolution.EmbeddedResolution.MaxContactOpenCover
