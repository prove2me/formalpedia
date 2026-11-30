-- Prove2me | solution 1 for PositivityTheory.Xgn.nonvanishing_points_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:39:07.667327+00:00
-- url     : https://prove2.me/submissions/cff400ba-164f-4195-aa70-7e99b49de747

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_d0.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNonvanishingDense
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_5c.hex_52.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_NonvanishingPointsDense
import Theorems.hex_43.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FiniteSeparatingModel_proof_59fe66e6e306
import Theorems.hex_b9.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NoetherProjection_proof_65b4dea3ff0d
import Theorems.hex_88.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NonvanishingDense_proof_a3447d54936b
import Theorems.hex_37.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PolyNonvanishDense_proof_de87f7ac635d
import Theorems.hex_6d.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatPrimeDense_proof_9d77bb516c00
import Theorems.hex_67.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsBounded_proof_671503a58d50
import Theorems.hex_b7.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsLiftToZeros_proof_20ae74ee621a
import Theorems.hex_84.hex_47.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsNear_proof_821536a8ed45


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (d : ℕ) (f : MRing ι), IsArithVar P d → f ∉ P → mcPts P ⊆ closure {z | z ∈ mcPts P ∧ evC z f ≠ 0} := by
  exact GroundTheory.Heights₂.Heights.HilbertSamuel.NonvanishingDense.proof
    (GroundTheory.Heights₂.Heights.HilbertSamuel.RatPrimeDense.proof
      (GroundTheory.Heights₂.Heights.HilbertSamuel.FiniteSeparatingModel.proof
        GroundTheory.Heights₂.Heights.HilbertSamuel.NoetherProjection.proof
        GroundTheory.Heights₂.Heights.HilbertSamuel.RootsLiftToZeros.proof)
      GroundTheory.Heights₂.Heights.HilbertSamuel.RootsNear.proof
      GroundTheory.Heights₂.Heights.HilbertSamuel.RootsBounded.proof
      GroundTheory.Heights₂.Heights.HilbertSamuel.PolyNonvanishDense.proof)
end PositivityTheory.Xgn
