-- Prove2me | solution 2 for GlobalTheory.GoodMultipleLevel.coprime_M_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:27:27.286878+00:00
-- url     : https://prove2.me/submissions/acb76e77-73f7-4dcc-848b-9f1fdad7bdfc

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_52.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodLevelMultipleSameAdelicPart
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_94.hex_c0.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_dvd
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ce.hex_e5.Thm_GlobalTheory_Ex_TwNest_Mult_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_7b.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_ff.hex_5a.Thm_GlobalTheory_KeyFam_Val_pow
import Theorems.hex_62.hex_0b.Thm_GlobalTheory_KeyRoot_IsVal_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_fe.hex_74.Thm_GlobalTheory_PerfectPairing_Val_mul_left
import Theorems.hex_bb.hex_da.Thm_GlobalTheory_RelExp_HolAt_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_SS_FrobLB_Fix_pow
import Theorems.hex_9c.hex_39.Thm_GlobalTheory_SimilUnit_IsVal_pow
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Specialise_Specializes_pow
import Theorems.hex_83.hex_95.Thm_GlobalTheory_TateTower_LevelIso_pow
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_ThetaCompare_Reg_pow
import Theorems.hex_97.hex_ba.Thm_GlobalTheory_TorsionLift_Im_pow
import Theorems.hex_a6.hex_7e.Thm_GlobalTheory_UT_CoefField_HE_pow
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_8c.hex_65.Thm_GlobalTheory_UU_CubWeil_mul_left
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_ZH_FrameNorm_Reg_pow
import Theorems.hex_79.hex_93.Thm_GlobalTheory_ZH_PowSec_Reg_pow
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.GoodMultipleLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.GoodMultipleLevel
theorem _root_.solution {M d : ℕ} (hM : M ≠ 0) (hd : d.Prime) (hd2 : d ≠ 2) :
    Nat.Coprime M ((2 * (M / d ^ M.factorization d)) ^ 2 + d) := by
  set c := M / d ^ M.factorization d with hc
  have hnc : ¬ d ∣ c := Nat.not_dvd_ordCompl hd hM
  have hmul : d ^ M.factorization d * c = M := Nat.ordProj_mul_ordCompl_eq_self M d
  apply Nat.coprime_of_dvd
  intro q hq hqM hqN
  have hqd : q ∣ d → q = d := fun h => (Nat.prime_dvd_prime_iff_eq hq hd).1 h
  by_cases hqc : q ∣ c
  · have h1 : q ∣ (2 * c) ^ 2 := Dvd.dvd.pow (Dvd.dvd.mul_left hqc 2) two_ne_zero
    have h2 : q ∣ d := (Nat.dvd_add_right h1).1 hqN
    exact hnc (hqd h2 ▸ hqc)
  · rw [← hmul] at hqM
    have h1 : q ∣ d ^ M.factorization d := ((Nat.Prime.dvd_mul hq).1 hqM).resolve_right hqc
    have h2 := hqd (hq.dvd_of_dvd_pow h1)
    subst h2
    have h3 : q ∣ (2 * c) ^ 2 := (Nat.dvd_add_left (dvd_refl q)).1 hqN
    have h4 := (Nat.Prime.dvd_mul hq).1 (hq.dvd_of_dvd_pow h3)
    rcases h4 with h | h
    · exact hd2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
    · exact hnc h
end GlobalTheory.GoodMultipleLevel
