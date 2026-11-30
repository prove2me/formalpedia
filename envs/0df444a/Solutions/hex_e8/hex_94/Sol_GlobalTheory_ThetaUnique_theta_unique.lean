-- Prove2me | solution 1 for GlobalTheory.ThetaUnique.theta_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:51:34.366044+00:00
-- url     : https://prove2.me/submissions/b044abea-12a5-4b5f-b286-11cef81253a2

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_a4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHarishChandraDiscreteSeriesStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirstStatement
import Definitions.hex_59.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMinimalKTypeSecondMemberStatement
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEqStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPairStatement
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestLeastDegreeMirror
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_3b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegreeStatement
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembersStatement
import Definitions.hex_49.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalForallMapMemStatement
import Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointIntertwinerDiscreteSeriesDescendsStatement
import Definitions.hex_56.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearMapTensorOfPairingStatement
import Definitions.hex_91.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaCorrespondenceFockDsUniqueness
import Theorems.hex_a9.hex_bb.Thm_GlobalTheory_ThetaUnique_general
import Theorems.hex_77.hex_85.Thm_GlobalTheory_ThetaUnique_gapGt_mono
import Theorems.hex_44.hex_29.Thm_GlobalTheory_LeastDegree_lowest_least_degree
import Theorems.hex_2d.hex_67.Thm_GlobalTheory_LeastDegree_lowest_least_degree_mirror
import Theorems.hex_ee.hex_7f.Thm_GlobalTheory_T_casimir_number_identity_dualPair
import Theorems.hex_54.hex_eb.Thm_GlobalTheory_T_lowestKTypes_jointHarmonicShape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnique
namespace GlobalTheory.ThetaUnique
theorem _root_.solution : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → admQ5 X → admQ7 → admQ8 →
    ArchimedeanRallisFirst X → ArchimedeanRallisSecond X → ArchimedeanRallisUpDownLine X := by
  intro X _ h2 hD h5 h7 h8 h1 hii
  refine ⟨fun t al be ga de h => ?_, fun t al be ga de h => ?_⟩
  · obtain ⟨⟨hp, hp', -⟩, hs, -⟩ := GlobalTheory.T.lowestKTypes_jointHarmonicShape t al be ga de h.1
    obtain ⟨hf, hf'⟩ := GlobalTheory.LeastDegree.lowest_least_degree X hD t al be ga de h.1
    have ht := h.1.1
    have hn := h.1.2.1
    refine general X h2 hD h5 h7 h8 (by omega) (by omega) hp hp' (gapGt_mono h.2.1 (by omega))
      (gapGt_mono h.2.2.1 (by omega)) hs hf hf' ?_ (h1.1 _ _ _ _ _ h) (hii.1 _ _ _ _ _ h)
    have := (GlobalTheory.T.casimir_number_identity_dualPair t al be ga de h.1).1
    rw [show al.length + de.length + t + (ga.length + be.length) =
        al.length + be.length + ga.length + de.length + t by omega,
      show al.length + be.length + (ga.length + de.length) =
        al.length + be.length + ga.length + de.length by omega, this]
    push_cast; ring
  · obtain ⟨⟨hp, -, hp'⟩, -, hs⟩ := GlobalTheory.T.lowestKTypes_jointHarmonicShape t al be ga de h.1
    obtain ⟨hf, hf'⟩ := GlobalTheory.LeastDegree.lowest_least_degree_mirror X hD t al be ga de h.1
    have ht := h.1.1
    have hn := h.1.2.1
    refine general X h2 hD h5 h7 h8 (by omega) (by omega) hp hp' (gapGt_mono h.2.1 (by omega))
      (gapGt_mono h.2.2.1 (by omega)) hs hf hf' ?_ (h1.2 _ _ _ _ _ h) (hii.2 _ _ _ _ _ h)
    obtain ⟨h3, h4⟩ := GlobalTheory.T.casimir_number_identity_dualPair t al be ga de h.1
    rw [show al.length + de.length + (ga.length + be.length + t) =
        al.length + be.length + ga.length + de.length + t by omega,
      show al.length + be.length + (ga.length + de.length) =
        al.length + be.length + ga.length + de.length by omega, h4, h3]
    push_cast; ring
end GlobalTheory.ThetaUnique
