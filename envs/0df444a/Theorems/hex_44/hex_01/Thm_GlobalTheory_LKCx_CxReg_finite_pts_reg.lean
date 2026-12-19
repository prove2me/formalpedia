-- Prove2me | Theorems.hex_44.hex_01.Thm_GlobalTheory_LKCx_CxReg_finite_pts_reg
-- name    : GlobalTheory.LKCx.CxReg.finite_pts_reg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:14:20.888958+00:00
-- url     : https://prove2.me/theorems/4401933d-84a2-5568-a7ac-5707972a4603
-- title:
--   Cx Reg: finite pts reg
-- statement:
--   The Cx Reg construction uses the finite pts reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSummandEqTermOfAOne.lean#L40-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassSummandEqTermOfAOne.lean#L40-L57

import Mathlib
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CxTotalEqFullSumIrrOfCxCountReg
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyOfRegAfOfFixL
import Definitions.hex_62.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
import Definitions.hex_eb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermIntegralExpression
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermRealTrivialisation
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumConjClasses
import Definitions.hex_60.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerOrbitSumConjugate
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairWeightInvariantFormGroupConjStatement
import Definitions.hex_28.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalSumAtPlaceDecomposition
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSumStatement
import Definitions.hex_9a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairWeightSupportFiniteOfFiniteFixingStatement
import Definitions.hex_98.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeightedPairOrbitsOfFiniteWeightedFixedPoiStatement
import Definitions.hex_86.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparableFormGroupElementFixesUniquePositiveLineStatement
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullSumRegroup
import Definitions.hex_20.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralTestFunctionFirst
import Definitions.hex_29.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralTestFunctionSecond
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMarkedPairClassesDegreeOneTermNeZeroStatement
import Definitions.hex_89.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSummandEqTermOfAOne
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f2.hex_f5.Thm_Formalism_FourierDecayAlt_P_FixedPointsGramVector_gram_herm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_94.hex_cb.Thm_Formalism_L2_G_gram_herm
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_85.hex_14.Thm_Formalism_MainNotions_LocalOrbitGerms_grp
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_AutFunCounterexample_gram_herm
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_e5.hex_cd.Thm_GlobalTheory_UPel_HT_Datum_gram_herm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_78.hex_ea.Thm_PI_TermsAtPtFiniteW_HeisW_hsym
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx GlobalTheory.LKCx.CxReg
open GlobalTheory.LKCx.Regroup
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.CxReg.finite_pts_reg (G : HTGroup p) (ha : G.a = 1) (v : InfinitePlace G.F) (hv : sigPosH (G.gram_herm v) = 1)
    (L : G.Level) (f : G.GAf → ℂ) (hf : IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f)
    (hreg : ∀ g, f g ≠ 0 → RegAf G g) (K' : Subgroup (Gr G 1)) (f' : Gr G 1 → ℂ)
    (hf' : IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' f') (β : G.Cˣ) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ)
    (hx : Triv G (AfP p) β x t) (hsym : sh G β = β) (htr : ∃ z : (ℝ ⊗[ℚ] G.C)ˣ, Triv G ℝ β z 1) :
    Set.Finite {q : Pts G v β x t hx L.K.toSubgroup K' | ∃ y : grp G β, FixL G v β y (Quot.out q).2.1 ∧
      f ((Quot.out q).1.1⁻¹ * toAfF G β x t hx y * (Quot.out q).1.1) *
        f' ((Quot.out q).1.2⁻¹ * toP1 G β y * (Quot.out q).1.2) ≠ 0} := by sorry
