-- Prove2me | solution 1 for GlobalTheory.T.crystalline_class_from_monodromy_kernel_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:04:57.407278+00:00
-- url     : https://prove2.me/submissions/c851e5d9-4d23-4c77-9043-6060bda48b51

import Mathlib
import Definitions.hex_f1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineClassFromMonodromyKernelElement
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_39.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineClassFromMonodromyKernelElementStatement
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main
import Theorems.hex_b4.hex_44.Thm_GlobalTheory_AcrisPrism_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c0.hex_d8.Thm_GlobalTheory_BKBasis_main
import Theorems.hex_91.hex_28.Thm_GlobalTheory_BKCoord_main
import Theorems.hex_7b.hex_75.Thm_GlobalTheory_BKGal_CrisTensDR_main
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_BKGal_ExtClass_main
import Theorems.hex_4b.hex_7a.Thm_GlobalTheory_BKGal_IdentRank_main
import Theorems.hex_b4.hex_32.Thm_GlobalTheory_BKGal_JumpDR_Horiz_main
import Theorems.hex_31.hex_60.Thm_GlobalTheory_BKGal_PackMap_main
import Theorems.hex_fa.hex_d9.Thm_GlobalTheory_BKGal_StableFix_main
import Theorems.hex_31.hex_90.Thm_GlobalTheory_BKGal_UnitDatum_main
import Theorems.hex_ac.hex_7a.Thm_GlobalTheory_BKReal_Full_main
import Theorems.hex_51.hex_e9.Thm_GlobalTheory_BKReal_OfCrystal_main
import Theorems.hex_f5.hex_32.Thm_GlobalTheory_BK_CoordInv_main
import Theorems.hex_e8.hex_62.Thm_GlobalTheory_CocycleNat_main
import Theorems.hex_2a.hex_1e.Thm_GlobalTheory_CokerFinLen_main
import Theorems.hex_78.hex_89.Thm_GlobalTheory_CoverOne_main
import Theorems.hex_7b.hex_5b.Thm_GlobalTheory_CrisComparison_main
import Theorems.hex_8f.hex_70.Thm_GlobalTheory_CrysGalValue_main
import Theorems.hex_be.hex_72.Thm_GlobalTheory_CrysIndep_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_f3.hex_85.Thm_GlobalTheory_DeRhamIdent_main
import Theorems.hex_e3.hex_3d.Thm_GlobalTheory_DegreeRaise_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_24.hex_1f.Thm_GlobalTheory_ExtClass_main
import Theorems.hex_33.hex_02.Thm_GlobalTheory_FrobeniusPower_main
import Theorems.hex_eb.hex_62.Thm_GlobalTheory_GKinfStable_main
import Theorems.hex_69.hex_7f.Thm_GlobalTheory_GalStep_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_65.hex_c5.Thm_GlobalTheory_InertiaEigenvalues_PowerSeriesFree_main
import Theorems.hex_e3.hex_8e.Thm_GlobalTheory_InertiaMod_main
import Theorems.hex_a7.hex_0b.Thm_GlobalTheory_IntConnTaylor_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_83.hex_2e.Thm_GlobalTheory_JumpsOfM_main
import Theorems.hex_e7.hex_0d.Thm_GlobalTheory_KinfFin_main
import Theorems.hex_48.hex_2e.Thm_GlobalTheory_KummerMove_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_1d.hex_1a.Thm_GlobalTheory_MuOfEps_main
import Theorems.hex_8a.hex_d3.Thm_GlobalTheory_NatCastNormLtOne_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_06.hex_7c.Thm_GlobalTheory_PowKill_main
import Theorems.hex_d5.hex_a3.Thm_GlobalTheory_Prism_LocalValue_main
import Theorems.hex_31.hex_eb.Thm_GlobalTheory_Proof_cokernel_latticeMap_killed_by_prime_pow_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_c3.hex_81.Thm_GlobalTheory_TameAct_main
import Theorems.hex_96.hex_a7.Thm_GlobalTheory_TameCoverGen_main
import Theorems.hex_cd.hex_cb.Thm_GlobalTheory_TameCover_main
import Theorems.hex_f7.hex_15.Thm_GlobalTheory_TaylorBasis_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BhattScholzeCrystallineLattices → GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (Pl : LocPrime l) (AI : LocAinf l Pl), IsStd Pl AI → ∀ (N η H : ℕ) (Sig : Finset (ZMod e)) (U : Finset ℤ), GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.Numerics l e N η H Sig U → ∀ T : QLat LL, IsGood a ϖ Pl T Sig U → ∀ Pk : Pack a ϖ η H T, ∀ c ∈ latticeFiniteCocycles (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.L, ∃ y ∈ Pk.D.Y, Pk.D.Mon y = 0 ∧ Pk.R.ClassOf y ((l : ↥LL.1) ^ GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.eW N (maxPeriod l Sig) • c) := by
  first | exact @GlobalTheory.BKGal.ExtClass.main | exact GlobalTheory.BKGal.ExtClass.main | (intros; apply GlobalTheory.BKGal.ExtClass.main <;> assumption)
end _root_.GlobalTheory.T
