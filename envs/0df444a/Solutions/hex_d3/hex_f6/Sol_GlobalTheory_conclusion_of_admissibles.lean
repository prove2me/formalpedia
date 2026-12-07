-- Prove2me | solution 1 for GlobalTheory.conclusion_of_admissibles
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:04:22.231124+00:00
-- url     : https://prove2.me/submissions/682d3191-bef6-46eb-a313-5e769a37e175

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_10.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineRestrictFiniteExtensionJumps
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontainePropertiesAllPlaces
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StepsOfArtinReciprocityStatement
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTypeLocusStatement
import Definitions.hex_a4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutBoundOfSteps
import Definitions.hex_90.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenUnitLeOfFamily
import Definitions.hex_d6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatPowSubOneLe
import Definitions.hex_e9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConclusionOfLocalConditions
import Theorems.hex_b2.hex_77.Thm_GlobalTheory_conclusion_of_typeLocus
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_20.hex_33.Thm_GlobalTheory_EtaFromCut_etaBound_of_cut
import Theorems.hex_bd.hex_20.Thm_GlobalTheory_FontaineAdmissible_fontaineProperties_all_places
import Theorems.hex_34.hex_70.Thm_GlobalTheory_Pass_cutBound_of_steps
import Theorems.hex_06.hex_12.Thm_GlobalTheory_Per_ResFinite_adm12_elementDenominator
import Theorems.hex_69.hex_49.Thm_GlobalTheory_T_exists_type_locus
import Theorems.hex_3e.hex_22.Thm_GlobalTheory_T_steps_of_artin_reciprocity
import Theorems.hex_2b.hex_67.Thm_GlobalTheory_typePrimeBound_of_etaBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (D : D7) (P : Pend D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (C : ℝ) (CT : ℕ), 8 * (CT : ℝ) ≤ C → SumRepresentations.adm5 D → EigSpan P → TieInePoly D → admT (D := D) CT → LocalPushoutProposition (D := D) → ResidualAbsIrreducible (D := D) → TypePrimeChoiceLemmas (D := D) → admDZ P → GaloisFamilyConditions (D := D) → admG5 (D := D) → admG6 (D := D) → GlobalTheory.TypeLeaf.SerLoc D → admTB (D := D) HW F → admBK (D := D) → admBC (D := D) → LocalGlobalCompatibilityAlt (D := D) → SumRepresentations.tie0 D → tieChi (D := D) → PairedCharacterCondition.aux₃ (D := D) C CT := by
  intro hGAR D P HW F C CT hC hadm5 hEig hTie hT hLOC hRbar hN5g hDZ hG14 hG5 hG6 hSer hTB hBK hBC hLGC htie0 htieChi
  have hSteps : StepsNoCut := GlobalTheory.T.steps_of_artin_reciprocity hGAR
  have hCent : CentralElt D := hSteps.2.1 hSteps.1 D P
  have hl5 := GlobalTheory.Pass.cutBound_of_steps hSteps D P HW F CT hadm5 (GlobalTheory.Per.ResFinite.adm12_elementDenominator D) hTie hT hLOC hRbar hN5g hDZ hG14 hG5 hG6 hTB
    hBK hBC hLGC (GlobalTheory.FontaineAdmissible.fontaineProperties_all_places D) htie0 htieChi
  have hcut := GlobalTheory.T.exists_type_locus D P hSer hBC hLGC htie0 hadm5 hEig hCent
  have h3 : CongruenceAtTypePrimes (D := D) CT (CongruenceLocalDecomposition CT) := conclusion_of_typeLocus P CT hcut hl5
  have h4 : CongruenceAtTypePrimes (D := D) CT (EtaBound CT) := by
    intro i k k' hkk' hl r ρ hr hdec eta s S sg U h1 h2 h3' h4 h5 h6 h7 h8
    exact GlobalTheory.EtaFromCut.etaBound_of_cut D CT i k ρ eta
      (h3 i k k' hkk' hl r ρ hr hdec eta s S sg U h1 h2 h3' h4 h5 h6 h7 h8)
  exact GlobalTheory.typePrimeBound_of_etaBound D C CT hC h4
end GlobalTheory
