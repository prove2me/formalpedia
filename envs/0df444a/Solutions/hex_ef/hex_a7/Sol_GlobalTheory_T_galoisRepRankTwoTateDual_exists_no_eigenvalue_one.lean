-- Prove2me | solution 1 for GlobalTheory.T.galoisRepRankTwoTateDual_exists_no_eigenvalue_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T14:06:19.017569+00:00
-- url     : https://prove2.me/submissions/3e382d86-75ed-4e11-8be0-958072d15b85

import Mathlib
import Definitions.hex_94.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualExistsNoEigenvalueOne
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
import Definitions.hex_dc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCommutatorDetNonzeroStatement
import Definitions.hex_0c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisRepRankTwoTateDualExistsNoEigenvalueOneStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_68.hex_c8.Thm_Formalism_L2_Th1_D_TranslateJetMomentLawAnyIdempotentLevel_dual1
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_89.hex_7f.Thm_GlobalTheory_Ord2_galoisRepRankTwoTateDual_exists_no_eigenvalue_one_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (e : ℕ) (S : Finset Pl) (A : ValuationSubring Ω) (W : R2 Ω l), Nf e S A W → ∃ g, (mat (dual1 W) g - 1).det ≠ 0 := by
  first | exact @GlobalTheory.Ord2.galoisRepRankTwoTateDual_exists_no_eigenvalue_one_alt | exact GlobalTheory.Ord2.galoisRepRankTwoTateDual_exists_no_eigenvalue_one_alt | (intros; apply GlobalTheory.Ord2.galoisRepRankTwoTateDual_exists_no_eigenvalue_one_alt <;> assumption)
end _root_.GlobalTheory.T
