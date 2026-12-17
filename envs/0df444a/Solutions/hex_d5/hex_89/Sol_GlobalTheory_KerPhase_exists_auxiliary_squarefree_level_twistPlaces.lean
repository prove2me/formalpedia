-- Prove2me | solution 1 for GlobalTheory.KerPhase.exists_auxiliary_squarefree_level_twistPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:36:09.911909+00:00
-- url     : https://prove2.me/submissions/5d30e2c3-b1f6-447f-9863-02690f997072

import Mathlib
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_3e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaPrimeIsAuxiliarySplitSquarefreeLevel
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseTupleThetaSpanHasType
import Definitions.hex_a7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelVectorMovedByRootsOfUnity
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfOrderDvd
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLevelDatumReferenceTupleSmallField
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_0d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicFormEqRationalPhaseKernelSeries
import Theorems.hex_e1.hex_16.Thm_GlobalTheory_KerPhase_jacobi_of_card
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_1c.hex_e0.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_mul_right
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e9.hex_25.Thm_Formalism_IrreducibleCountingLemmas_Z_BN_Kills_mul_right
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_12.hex_79.Thm_Formalism_L2_Host_LevelTied_prime
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_b2.hex_a2.Thm_GlobalTheory_Dict_DualMark_mem_of_dvd
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_d2.hex_ef.Thm_GlobalTheory_EX_HostGood_pde_mod
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_31.hex_5c.Thm_GlobalTheory_HalfCompare_mem_of_dvd
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_0a.hex_aa.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalRayLevels_auxiliarySplitSquarefreeLevel_one
import Theorems.hex_74.hex_4a.Thm_GlobalTheory_LevelPairing_mem_of_dvd
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_18.hex_d1.Thm_GlobalTheory_Mem_Th_AdmE_mul_right
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_00.hex_23.Thm_GlobalTheory_SeriesTie_IsRatScalar_mul_right
import Theorems.hex_fa.hex_c0.Thm_GlobalTheory_SeriesTie_PlacesGood_coprime_of_level
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT Formalism.IndefR.Datum GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.OnCmp
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries GlobalTheory.ConjTwist GlobalTheory.FlatVecSum GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels
open GlobalTheory.BigOn.Exp.SerBase
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KerPhase
variable {D : D7}
namespace GlobalTheory.KerPhase
theorem _root_.solution {Q : Finset (Formalism.L2.DIV.Pl D.host.E)} (hpl : Lev.IsTwistPlaces D.host.g Q)
    (hoff : ∀ PP ∈ Q, ((D.host.QS * D.host.q * D.host.d * D.sp.T : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) {p : ℕ}
    (hp : p = D.host.pde ∨ p = D.host.pde') (hQ : ∀ PP ∈ Q, (p : 𝓞 D.host.E) ∈ PP.asIdeal) :
    ∃ pd : ℕ, IsAuxiliarySplitSquarefreeLevel D (D.host.g 0 * D.host.g 1) pd ∧ pd ∣ D.host.pde * D.host.pde' ∧
      ∀ PP ∈ Q, (pd : 𝓞 D.host.E) ∈ PP.asIdeal := by
  rcases Q.eq_empty_or_nonempty with rfl | ⟨PP, hPP⟩
  · exact ⟨1, auxiliarySplitSquarefreeLevel_one _, one_dvd _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have h1 : p.Prime ∧ p % 15 = 1 ∧ p ∈ D.host.levelPrimes ∧ (∀ k, p ≠ D.host.g k) ∧ p ∣ D.host.pde * D.host.pde' := by
    rcases hp with rfl | rfl
    · exact ⟨D.host.pde_prime, D.host.pde_mod.1, D.host.pde_level.1, fun k => (D.host.pde_ne_g k).1, dvd_mul_right _ _⟩
    · exact ⟨D.host.pde'_prime, D.host.pde_mod.2, D.host.pde_level.2, fun k => (D.host.pde_ne_g k).2, dvd_mul_left _ _⟩
  obtain ⟨hpr, h15, hl, hg, hdv⟩ := h1
  obtain ⟨q, hq, hc, -⟩ := (hpl PP hPP).1
  have hj := jacobi_of_card hpr hq hc (hQ PP hPP) fun h =>
    hoff PP hPP (GlobalTheory.HalfCompare.mem_of_dvd h ((dvd_mul_left _ _).mul_right _))
  have hpq : p ≠ D.host.q := fun e =>
    hoff PP hPP (GlobalTheory.HalfCompare.mem_of_dvd (hQ PP hPP) (e ▸ ((dvd_mul_left _ _).mul_right _).mul_right _))
  refine ⟨p, ⟨hpr.odd_of_ne_two (by omega), hpr.prime.squarefree, fun p' hp' hd => ?_,
      Nat.Coprime.mul_right ((Nat.coprime_primes hpr (D.host.g_prime 0)).2 (hg 0))
        ((Nat.coprime_primes hpr (D.host.g_prime 1)).2 (hg 1)),
      (GlobalTheory.SeriesTie.PlacesGood.coprime_of_level hpr (fun h => hoff PP hPP (GlobalTheory.HalfCompare.mem_of_dvd (hQ PP hPP)
        ((((Nat.dvd_of_mem_primeFactors h).mul_right _).mul_right _).mul_right _))) hpq hl).symm⟩, hdv, hQ⟩
  rw [(Nat.prime_dvd_prime_iff_eq hp' hpr).1 hd]
  exact hj
end GlobalTheory.KerPhase
