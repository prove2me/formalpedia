-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc.realStableX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:54:12.276403+00:00
-- url     : https://prove2.me/submissions/67b5e763-ea4e-44d5-91fd-60096fe3c7bb

import Mathlib
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealStableOfCharacters
import Definitions.hex_1e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricExpansionOfParts
import Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqualityOfGeomExpansion
import Definitions.hex_a6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceInputsImplyCuspidalTrace
import Definitions.hex_59.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalTraceMultiplicityGiven
import Definitions.hex_69.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesOddRankGap
import Definitions.hex_c7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalSpectrumFinitenessOfDecayHarishChandraStatement
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceEqXOfGeomExpansionX
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_75.hex_f2.Thm_GlobalTheory_FinAdIdent_HasDiv_conj
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_f9.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_cxRoots_spec
import Theorems.hex_7f.hex_f5.Thm_GlobalTheory_IsLogBounded_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_bb.hex_b8.Thm_GlobalTheory_Orb_HasOrbInt_orbInt_eq
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_84.hex_ad.Thm_GlobalTheory_T_centralizer_torusEllipticElement_realPlace
import Theorems.hex_0d.hex_1b.Thm_GlobalTheory_T_compactRealPlace_torusClasses_signVectors
import Theorems.hex_00.hex_66.Thm_GlobalTheory_T_finsum_discreteSeriesCharacter_eq_weylCharacter
import Theorems.hex_99.hex_bc.Thm_GlobalTheory_T_isRegularSemisimple_torusEllipticElement_realPlace
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc
set_option maxHeartbeats 1000000
namespace GlobalTheory.PsCo.Pc
theorem _root_.solution : RealStableX := by
  intro D V lam S M μa fa hodd hlam hM hμa hfa hO P ρ dt hdt
  have hf := hfa ρ
  have := (M.ds ρ).1
  have := hμa (placeOf D ρ)
  have hl : Formalism.QuantumDeterminants.IsHCParam (M.lam ρ) := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨fun a b hab => ?_, fun a => ⟨lam ρ a - k, ?_⟩⟩
    · rw [hM, hM]; exact_mod_cast hlam ρ hab
    · rw [hM, hk]; push_cast; ring
  rw [Phi, PhiReal]
  split_ifs with hc
  · obtain ⟨hfin, y, θ, hbij, hexp, hconj⟩ := GlobalTheory.T.compactRealPlace_torusClasses_signVectors V M ρ P hc
    have hval : ∀ q : XSet P (placeOf D ρ).Completion V.gram, orbCls (J := V.gram) (μa (placeOf D ρ)) dt (fa (placeOf D ρ)) q =
        conj (dsChar (M.ε ρ) (M.lam ρ) (θ q)) / (dt.real univ : ℂ) := by
      intro q
      obtain ⟨hH, hR, hvol, hcpt⟩ := GlobalTheory.T.centralizer_torusEllipticElement_realPlace V P ρ dt q.2.choose_spec.choose_spec.2
      obtain ⟨g, hg⟩ := hconj q
      have := hO ρ _ (GlobalTheory.T.isRegularSemisimple_torusEllipticElement_realPlace V P ρ q.2.choose_spec.choose_spec.2) (hcpt.2 hc) g (θ q) hg (centMeas _ dt)
      rw [orbCls, this.orbInt_eq, hvol]
    have : Finite (XSet P (placeOf D ρ).Completion V.gram) := hfin.to_subtype
    have hlam' : M.lam ρ = fun a => ((lam ρ a : ℤ) : ℝ) := funext (hM ρ)
    have hinj : Function.Injective (cxRoots (embOverOf D ρ).1 P) := by
      have := P.2.2.1.separable.map (f := (embOverOf D ρ).1)
      rw [cxRoots_spec] at this
      exact Polynomial.separable_prod_X_sub_C_iff.1 this
    have h2 := GlobalTheory.T.finsum_discreteSeriesCharacter_eq_weylCharacter V.rank (M.ε ρ) (lam ρ) (cxRoots (embOverOf D ρ).1 P) _ y θ hodd hinj hbij hexp
    rw [finsum_congr hval, hlam', ← h2]
    have := Fintype.ofFinite (XSet P (placeOf D ρ).Completion V.gram)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, Finset.sum_div]
  · refine (finsum_congr fun q => ?_).trans finsum_zero
    obtain ⟨hH, hR, hvol, hcpt⟩ := GlobalTheory.T.centralizer_torusEllipticElement_realPlace V P ρ dt q.2.choose_spec.choose_spec.2
    exact (hf.orb_noncompact _ (GlobalTheory.T.isRegularSemisimple_torusEllipticElement_realPlace V P ρ q.2.choose_spec.choose_spec.2) (mt hcpt.1 hc) _).orbInt_eq
end GlobalTheory.PsCo.Pc
