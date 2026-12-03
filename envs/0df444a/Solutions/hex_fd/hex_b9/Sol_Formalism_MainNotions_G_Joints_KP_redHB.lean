-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.KP.redHB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:59:54.672654+00:00
-- url     : https://prove2.me/submissions/f80fd690-1cee-4080-901b-0b2a49212215

import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_bb.hex_4c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DescendingProdEqFactorialChoose
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_47.hex_ba.Def_Formalism_GrowthSums_FactorialBaseGrowth_Coarse
import Definitions.hex_14.hex_ae.Def_Formalism_GrowthSums_FactorialBaseGrowth_Harmonic
import Definitions.hex_7a.hex_64.Def_Formalism_GrowthSums_FactorialBaseGrowth_LogCoef
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Definitions.hex_0e.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_BinomialExpansionCoeffZeroOfDeg
import Definitions.hex_1a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemBoundedDegreeExponentsIff
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_e7.hex_c7.Def_Lemmata_MiscLemmasE_Imports
import Definitions.hex_17.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_InitialMinorTransposeMemHighestWeight
import Theorems.hex_1d.hex_b6.Thm_Formalism_MainNotions_G_Joints_KP_evaluation_reduction_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.KP
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.GradedWeylDivisibility
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
namespace Formalism.MainNotions.G.Joints.KP
theorem _root_.solution : RedHB := by
  intro R S _ _ φ r c ka f hf A _ _ b g u hg hbg hlow hdiag
  letI : Algebra R A := ((algebraMap S A).comp φ).toAlgebra
  have hg' : IsUnit (aeval (R := R) (fun x : Fin (r + 1) × Fin (r + 1) => g x.1 x.2) (genMat R (r + 1)).det) := by
    rw [aeval_genMat_det] at hg ⊢; exact hg
  have hbg' : IsUnit (aeval (R := R) (fun x : Fin (r + 1) × Fin (r + 1) => (b * g) x.1 x.2)
      (genMat R (r + 1)).det) := by
    rw [aeval_genMat_det] at hbg ⊢; exact hbg
  rw [evaluation_reduction_eq φ (r + 1) (b * g) hbg hbg' f, evaluation_reduction_eq φ (r + 1) g hg hg' f]
  exact hf A b g u hg' hbg' hlow hdiag
end Formalism.MainNotions.G.Joints.KP
