-- Prove2me | solution 1 for GlobalTheory.KaExists.exists_kaVal_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:22:55.677216+00:00
-- url     : https://prove2.me/submissions/64dd7ad1-aa8c-4fa5-b95d-ec22312ad3b3

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_91.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsAdmissibleKeyNumericalDataPrimeTo
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_95.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCompleteDiscreteValuationRingWithResidues
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantIndependentOfSectionsStatement
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_7d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversalStatement
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversallyStatement
import Definitions.hex_8c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrixStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_a7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsSquareDetComparisonScaleSec
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ab.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtIffWit
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Definitions.hex_3d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIntegralKeyInvariantRuleCharZero
import Theorems.hex_2a.hex_01.Thm_GlobalTheory_KaExists_exists_coords
import Theorems.hex_37.hex_72.Thm_GlobalTheory_KaExists_exists_algebraicIndependent
import Theorems.hex_43.hex_8e.Thm_GlobalTheory_BoxSpan_exists_coords
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_4e.hex_62.Thm_GlobalTheory_KaIndep_Framed_g_eq
import Theorems.hex_e9.hex_3f.Thm_GlobalTheory_KaIndep_exists_coords
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_68.hex_65.Thm_GlobalTheory_KeyGalDesc_exists_keyPB_pair
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_KeyGalDesc_g_eq
import Theorems.hex_ab.hex_fd.Thm_GlobalTheory_KeyGeneric_exists_coords
import Theorems.hex_12.hex_65.Thm_GlobalTheory_KeyLine_IsLinePt_g_eq
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_40.hex_dd.Thm_GlobalTheory_T_exists_keyInvariant_algClosed_transversal
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_T_generic_sections_meet_transversally


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KaExists
open GlobalTheory.KeyGalDesc (g_eq exists_keyPB_pair)
namespace GlobalTheory.KaExists
theorem _root_.solution (hL : Out.Laws) (hD : KeyDesc) (x : KeyIn ℂ) {n l l' : ℕ}
    {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ} (hA : admitted x.P.g n l l' al) (hM : 1 ≤ degProd x.P.g n l l') :
    ∃ (s : Fin x.P.g → RR x n) (κ : ℂˣ), KaVal x n l l' al s κ := by
  obtain ⟨K, x₀, hK, h⟩ := hD ℂ x
  obtain ⟨φ, w, hv⟩ := (KeyVia.main _ _ x₀ x _).1.1 h
  obtain ⟨b, hb⟩ := (KeyBasis.main hL K x₀ n (le_trans (by norm_num) hA.1)).1
  choose t ht using fun s : RR x₀ n => (((KeyVia.main _ _ x₀ x _).2 φ w hv).1 n s).exists
  obtain ⟨T, hT⟩ := exists_algebraicIndependent K (Fin x.P.g × Fin (n ^ x₀.P.g))
  choose s hs using fun i => exists_coords x (fun j => t (b j)) (fun j => T (i, j))
  obtain ⟨d, z, ch, hz⟩ := GlobalTheory.T.generic_sections_meet_transversally hL K ℂ x₀ x φ w n b _ T s hA.1 hv hb (fun j => ht _) hT hs
  obtain ⟨κ, hκ⟩ := GlobalTheory.T.exists_keyInvariant_algClosed_transversal hL ℂ x n l l' al d s z ch hA (Nat.cast_ne_zero.2 (by omega)) hz
  exact ⟨s, κ, hκ⟩
end GlobalTheory.KaExists
