-- Prove2me | solution 1 for GlobalTheory.AbCoh.FDim.isClosed_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:56.997214+00:00
-- url     : https://prove2.me/submissions/16cc0e1b-7566-4093-b59f-9e50aed0d306

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_ba.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHomologyOneTwoDualResolutionStatement
import Definitions.hex_d0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeComplexMumfordBundleOriginStatement
import Definitions.hex_cf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupSchemeIdealGeneratedByDimElementsStatement
import Definitions.hex_f7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAmpleKernelFiniteSubgroupSchemeStatement
import Definitions.hex_df.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubfunctorStalkIdealCriterionStatement
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkOfSmoothLocalStatement
import Definitions.hex_cc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExactDualMapOfExactFibresOfIsRegularLocalRingStatement
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_17.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechCohomologyTrivialBundleAbelian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh GlobalTheory.AbCoh.FDim
namespace GlobalTheory.AbCoh.FDim
theorem _root_.solution (K : Type) [Field K] (A : Over (Sp K)) [GrpObj A] (p : Sp K) :
    IsClosed ({(η[A]).left.base p} : Set A.left) := by
  have hr : Set.range (η[A]).left.base = {(η[A]).left.base p} := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      have hs : Subsingleton (Sp K) := inferInstance
      obtain rfl : q = p := hs.elim q p
      rfl
    · rintro rfl
      exact ⟨p, rfl⟩
  rw [← hr]
  exact (η[A]).left.isClosedEmbedding.isClosed_range
end GlobalTheory.AbCoh.FDim
