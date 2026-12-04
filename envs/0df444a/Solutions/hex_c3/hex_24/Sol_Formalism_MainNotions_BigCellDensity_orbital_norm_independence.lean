-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.orbital_norm_independence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:37:26.066248+00:00
-- url     : https://prove2.me/submissions/8f22b39f-c3ca-40a2-9854-26b6d30d5aed

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Theorems.hex_63.hex_8d.Thm_Formalism_MainNotions_BigCellDensity_uw_inv
import Theorems.hex_8a.hex_43.Thm_Formalism_MainNotions_BigCellDensity_hsInner_eq
import Theorems.hex_23.hex_f8.Thm_Formalism_MainNotions_BigCellDensity_hsNormSq_isom_comp
import Theorems.hex_88.hex_57.Thm_Formalism_MainNotions_BigCellDensity_hsNormSq_comp_isom
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_31.hex_d5.Thm_Formalism_FourierDecayAlt_P_BigCellInversePair_uw_inv
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_87.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_CinL_apply
import Theorems.hex_a9.hex_f5.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_orbJ_pt
import Theorems.hex_34.hex_84.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_stabilizer_decomp_unitary_mul_unipotent
import Theorems.hex_25.hex_b4.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z
import Theorems.hex_2c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z_prime
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_f8.hex_b8.Thm_Formalism_FourierDecayAlt_P_fibre_orbit_description
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_17.hex_d2.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_inv
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel
namespace Formalism.MainNotions.BigCellDensity
theorem _root_.solution : OrbJNormIndep := by
  intro k r Wp Wq _ _ _ _ _ _ D F p hp g₁ g₂ hg₁ hg₂ hZ₁ hZ₂ hG _ _
  have hpos₁ : 0 < Gf k r D.z D.z' g₁ := by
    rw [← Formalism.FourierDecayAlt.P.ptG_spec k r D.z D.z' p g₁ hp hZ₁]
    exact hG
  obtain ⟨s, hs, s', hs', he⟩ := Formalism.FourierDecayAlt.P.fibre_orbit_description k r D.z D.z' (Formalism.FourierDecayAlt.P.Dx2.Rad.std D) g₁ hg₁ g₂ hg₂
    hpos₁ (by rw [hZ₁, hZ₂])
  obtain ⟨hA, hhA, nA, hnA, hfA, rfl⟩ := Formalism.FourierDecayAlt.P.Dx2.VV.stabilizer_decomp_unitary_mul_unipotent (Formalism.FourierDecayAlt.P.Dx2.VV.std_vector_z D) hs
  obtain ⟨hB, hhB, nB, hnB, hfB, rfl⟩ := Formalism.FourierDecayAlt.P.Dx2.VV.stabilizer_decomp_unitary_mul_unipotent (Formalism.FourierDecayAlt.P.Dx2.VV.std_vector_z_prime D) hs'
  have key := Formalism.FourierDecayAlt.P.Dx2.VV.orbJ_pt D p hp hg₁ hZ₁ hpos₁ hhA hnA hfA hhB hnB hfB F
  subst he
  rw [← key, Formalism.FourierDecayAlt.P.Dx2.VV.CinL_apply, ← hsInner_eq, ← hsInner_eq, ← hsNormSq, ← hsNormSq]
  unfold Formalism.FourierDecayAlt.P.Dx2.VV.Cin
  rw [hsNormSq_isom_comp _ (D.π_unitary hA hhA), hsNormSq_comp_isom _ _ (D.π'_unitary _ (uw_inv hhB))]
end Formalism.MainNotions.BigCellDensity
