-- Prove2me | solution 1 for GlobalTheory.NormSum.CoordAlg.normSum_coordinate_isAlgebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:43:24.528781+00:00
-- url     : https://prove2.me/submissions/845f318a-3e65-4a5e-95ad-eff5c657f8a3

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_e9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSumPairCoordinateAlgebraic
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_55.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSumPairCoordinateAlgebraicStatement
import Definitions.hex_20.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_NormSumCoefficientsIsAlgebraic
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_26.hex_d7.Thm_Formalism_FourierDecayAlt_Q_TInvW_coord
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_ae.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_coord
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord
import Theorems.hex_b7.hex_a4.Thm_Formalism_L2_Th1_Top_CalcPAux_inv_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_fb.hex_bc.Thm_GlobalTheory_EX_TieSame_nonempty_place
import Theorems.hex_7a.hex_3e.Thm_GlobalTheory_GLq_LabelDet_level_pos
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d8.hex_d3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TotallyPositiveExponents_level_pos
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_LFun_ConjParam_inv_mem
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LevelFibre_level_pos
import Theorems.hex_39.hex_c5.Thm_GlobalTheory_LocMod_Witness_nonempty_place
import Theorems.hex_7b.hex_c0.Thm_GlobalTheory_NormSum_CoordAlg_exists_prime_integralOver_gt
import Theorems.hex_e9.hex_d0.Thm_GlobalTheory_NormSum_CoordBound_nonempty_place
import Theorems.hex_ca.hex_21.Thm_GlobalTheory_NormSum_CoordBound_term_bound_of_jets
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_NormSum_Denom_exists_letters
import Theorems.hex_38.hex_55.Thm_GlobalTheory_NormSum_KernelAt_Cmb_out
import Theorems.hex_93.hex_cb.Thm_GlobalTheory_NormSum_Pair_level_pos
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_ed.hex_89.Thm_GlobalTheory_T_definiteThetaPair_terms_norms_independent_representatives
import Theorems.hex_c9.hex_56.Thm_GlobalTheory_T_jets_torsion_translates_cm_theta_product
import Theorems.hex_2d.hex_f1.Thm_PI_BiaddZpLinW_t0
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_a8.hex_a7.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_coord
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.CoordAlg
open Classical Formalism.UG Formalism.UG.P Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.NormSum.IntOver GlobalTheory.NormSum.RepAt GlobalTheory.NormSum.PtsMem
namespace GlobalTheory.NormSum.CoordAlg
theorem _root_.solution : _root_.GlobalTheory.FunPr.ThetaLocalInputs → (∀ D, GlobalTheory.NormSum.Inp D) → ∀ (D : D7) (δ t0 : ℂ) (Q : ℕ) (P : GlobalTheory.NormSum.Pair D ⊤ δ t0 Q)
    (h : Formalism.MainNotions.StandardLatticesGL3.GA D P.d) (U : GlobalTheory.NormSum.Tup D P.a P.d P.n), IsAlgebraic ℚ (P.coord h U) := by
  intro _hPr hI D δ t0 Q P h U
  obtain ⟨S, dl, hL⟩ := GlobalTheory.NormSum.Denom.exists_letters D
  obtain ⟨p, hpQ, hp, k', hk', htr⟩ := exists_prime_integralOver_gt D P.d h Q
  haveI : Fact p.Prime := ⟨hp⟩
  have hQ0 := P.level_pos
  have hsp : p ∣ Q → SplitIn D p := fun hd => absurd (Nat.le_of_dvd hQ0 hd) (by omega)
  obtain ⟨hterm, -, -⟩ := GlobalTheory.T.definiteThetaPair_terms_norms_independent_representatives D (hI D) ⊤ δ t0 Q P.crv P.pt0 P hQ0
  have hmem : P.coord h U ∈ Qbar := by
    unfold Pair.coord
    refine finsum_induction (· ∈ Qbar) (zero_mem _) (fun x y => add_mem) (fun x => ?_)
    refine mul_mem (inv_mem (natCast_mem _ _)) ?_
    obtain ⟨γ, k, γ', h1, h2, h3⟩ := (hI D).rep P.a p hp x.out
    rw [← hterm γ (Subgroup.subset_closure ⟨γ', h1⟩) k (Subgroup.subset_closure h2)]
    exact (CoordBound.term_bound_of_jets GlobalTheory.T.jets_torsion_translates_cm_theta_product D (hI D) S dl hL δ t0 Q P p hsp
      (CoordBound.nonempty_place p).some _ h k' hk' h3 htr U).1
  exact mem_algebraicClosure_iff.1 hmem
end GlobalTheory.NormSum.CoordAlg
