-- Prove2me | Theorems.hex_19.hex_62.Thm_GlobalTheory_UT_ClModel_rank_one_model
-- name    : GlobalTheory.UT.ClModel.rank_one_model
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:04:10.146474+00:00
-- url     : https://prove2.me/theorems/196266bc-a1d8-5e48-92c3-884b50288891
-- title:
--   Cl Model: rank one model
-- statement:
--   The Cl Model construction uses the rank one model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/RankOneModel.lean#L74-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Uniformization/RankOneModel.lean#L74-L105

import Mathlib
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionClause
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_44.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationAdjointEndomorphismsCommute
import Definitions.hex_5d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismActionUniformizationData
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinear
import Definitions.hex_d8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionDegenerationLinearUniformisation
import Definitions.hex_6f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiFunctionEqThetaOfPrimitiveLineBundle
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsSymmetricFrameAndTerms
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_6d.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_RankOneModel
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ClModel

theorem GlobalTheory.UT.ClModel.rank_one_model :
    ∃ (A : PolAV (Spec (CommRingCat.of (FractionRing (PowerSeries ℚ))))) (G : Over (Spec (CommRingCat.of (PowerSeries ℚ))))
      (_ : GrpObj G) (_ : IsCommMonObj G) (D : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ)))
      (U : Unif (maximalIdeal (PowerSeries ℚ)) D A G), Module.finrank ℤ D.toPre.X = 1 ∧
      Cl.Torsion U ∧ Cl.Galois U ∧ Cl.Functorial U ∧ Cl.FamilyRing U ∧ Cl.Balanced U ∧ Cl.SeriesVal D ∧
      (∃ (p : QkPt D.toPre (AlgebraicClosure (FractionRing (PowerSeries ℚ))) (3 ^ 2)) (x : _) (w : _),
        p.y ≠ 0 ∧ QkToAkU U.toUnifPre _ (3 ^ 2) p x ∧ TXFrame (3 ^ 2) p w) ∧
      ∃ (D' : DegData (PowerSeries ℚ) (maximalIdeal (PowerSeries ℚ))) (A' : PolAV (Spec (CommRingCat.of (FractionRing (PowerSeries ℚ)))))
        (G' : Over (Spec (CommRingCat.of (PowerSeries ℚ)))) (_ : GrpObj G') (_ : IsCommMonObj G'),
        IsSemiAbelian G' ∧ Nonempty (Unif (maximalIdeal (PowerSeries ℚ)) D' A' G') ∧
          Nonempty (IsPullDeg (RingHom.id _) D.toPre D'.toPre) := by sorry
