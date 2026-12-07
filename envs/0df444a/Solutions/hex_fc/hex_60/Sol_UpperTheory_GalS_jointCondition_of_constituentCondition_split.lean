-- Prove2me | solution 1 for UpperTheory.GalS.jointCondition_of_constituentCondition_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:46.401898+00:00
-- url     : https://prove2.me/submissions/42576970-8657-4d9d-9351-ca9f90359f82

import Definitions.hex_bb.hex_73.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_DistinctAbsIrredConstituents
import Definitions.hex_27.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefficientExtensionDecomposition
import Definitions.hex_bc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLocalCoefficients
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAway
import Definitions.hex_15.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionSetting
import Definitions.hex_6b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionAtGoodPoints
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Definitions.hex_6c.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_JointConditionOfConstituentConditionSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_65.hex_e7.Thm_GlobalTheory_T_absIrr_distinct_constituents_after_extension


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
namespace UpperTheory.GalS
theorem _root_.solution (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (hr : GoodR D.nd i r) (h : UpperTheory.GalS.DistinctAbsIrredConstituents D.nd i r) (hS : GlobalTheory.SplitCoef.OSplitAt D i) : AbsIrreducibleDistinct D i r := by
  obtain ⟨K', hK', hA, _, hK⟩ := h
  exact GlobalTheory.T.absIrr_distinct_constituents_after_extension D i r hS hr K' (algebraMap (Kf D.nd i) K') (fun x => (hK x).2)
end UpperTheory.GalS
