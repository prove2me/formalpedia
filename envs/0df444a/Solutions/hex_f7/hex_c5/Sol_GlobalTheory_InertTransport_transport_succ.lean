-- Prove2me | solution 1 for GlobalTheory.InertTransport.transport_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T05:40:56.157032+00:00
-- url     : https://prove2.me/submissions/2ea63dfc-4a7b-44bf-8fae-2932f83bf3c0

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_af.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertSatakeParametersEqOfIso
import Definitions.hex_d6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosetsStatement
import Definitions.hex_7a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegralStatement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosetsStatement
import Definitions.hex_9f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDoubleCosetOperatorEqInertHeckeOperator
import Definitions.hex_d9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalMemUnitaryGroupAntidiagonalStatement
import Definitions.hex_58.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalStdLatticeStabilizerMemMaxCompactStatement
import Definitions.hex_1d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrivOutsideInertDatumLocalEqStatement
import Definitions.hex_06.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertDatumLocalInjectiveOnTrivOutsideStatement
import Definitions.hex_1b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceIdempotentMulEqSelfOfSupported
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Definitions.hex_2f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorEigenGoodPlaceSecond
import Theorems.hex_06.hex_ef.Thm_GlobalTheory_InertTransport_rep_pull
import Theorems.hex_ae.hex_ec.Thm_GlobalTheory_InertTransport_sum_of_frame
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_InertTransport_sum_read_abs
import Theorems.hex_b9.hex_67.Thm_GlobalTheory_InertTransport_eigen_of_fin
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_d0.hex_ca.Thm_GlobalTheory_InertDCOp_dcOp_eq_heckeFunI
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_8d.hex_06.Thm_GlobalTheory_T_exists_trivOutside_inertDatum_local_eq
import Theorems.hex_14.hex_ec.Thm_GlobalTheory_T_inertDatum_local_injective_on_trivOutside
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_T_inertDatum_local_mem_unitaryGroup_antidiagonal
import Theorems.hex_81.hex_00.Thm_GlobalTheory_T_inertDatum_local_stdLatticeStabilizer_mem_maxCompact
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped TensorProduct
open GlobalTheory GlobalTheory.InertTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 800000
namespace GlobalTheory.InertTransport
theorem _root_.solution {D : D7} {cf : CharFrame D} {nch : NChoice D} {tp : TupTied D cf nch} (X : GlobalTheory.NJoin.RealAt D cf nch tp)
    {M : MtFam D} {rep : D.what₂.FT → NG.FinTyp D.host.E D.R.r} (A : GlobalTheory.NJoin.Agree X M rep) {μ : D.what₂.Tup}
    (hμ : Formalism.IndefR.RecTie.Used0 D μ) (j : Fin D.R.m) (k : ℕ) (hk : j.1 + 1 = k) (k1 : 1 ≤ k) (k2 : k ≤ D.R.m)
    (h : DIV.Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ (X.R.HV j (X.tupT μ)).H)
    (hh : GlobalTheory.Hk3.IsOpsV X.R j (X.tupT μ) h) (Pp : DIV.Pl D.host.E) (hG : GlobalTheory.Hk3.Good X.R (X.tupT μ) Pp) (d : List ℤ)
    (hd : GlobalTheory.Hk3.IsLab (Formalism.IndefR.Links.Vc D j) Pp d) (v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))
    (Dv : InertDatum D.host.E D.R.nV v Pp) (hv : NG.OverPl Pp v) :
    ∃ h0 : Formalism.UG.GU Dv.σw D.R.nV → ℂ, h0 ∈ Formalism.UG.Hecke ℂ (Formalism.UG.KU Dv.σw D.R.nV) ∧
      ∀ (f' : D.what₂.Mt μ (j.1 + 1)) (y' : (X.R.HV j (X.tupT μ)).H) (c : ℂ),
        X.R.extV j (X.tupT μ) y' = X.fn hμ j f' →
        (∀ κ ∈ Umax D.host.E D.R.nV, TrivOutside {v} κ →
          NG.rt D.host.E D.R.nV κ ((M μ k k1 k2).real (hk ▸ f')) = (M μ k k1 k2).real (hk ▸ f')) →
        heckeFunI D.host.E D.R.nV (Umax D.host.E D.R.nV) Dv h0 ((M μ k k1 k2).real (hk ▸ f')) =
          c • (M μ k k1 k2).real (hk ▸ f') →
        h Pp (Finsupp.single d 1) y' = c • y' := by
  subst hk
  have hp := rep_pull A.hF (A.PV j) (A.stdV j) hd hv
  obtain ⟨a, R₀, ha, hR₀, hs⟩ := hp
  have hq := GlobalTheory.InertDCOp.dcOp_eq_heckeFunI D.host.E D.R.nV v Pp Dv
    (GlobalTheory.T.inertDatum_local_mem_unitaryGroup_antidiagonal _ _ v Pp Dv) (GlobalTheory.T.inertDatum_local_stdLatticeStabilizer_mem_maxCompact _ _ v Pp Dv) (GlobalTheory.T.exists_trivOutside_inertDatum_local_eq _ _ v Pp Dv) (GlobalTheory.T.inertDatum_local_injective_on_trivOutside _ _ v Pp Dv) a ha
  obtain ⟨R₁, h0, hR₁, hh0, hsum⟩ := hq
  refine ⟨h0, hh0, fun f' y' c hy hfix hc => ?_⟩
  refine eigen_of_fin X j _ h hh Pp hG d y' c fun g hg => ?_
  refine sum_of_frame (A.PV j).ψ _ (A.PV j).onto _ R₀ (hs _) hy c (fun x => ?_) g hg
  exact sum_read_abs (A.PV j).ψ (A.eW μ hμ j) (X.fn hμ j f') ((M μ (j.1 + 1) k1 k2).real f') (A.a j) (A.real μ hμ j f')
    hR₀ hR₁ (fun l hl z => congrFun (hfix l hl.1 hl.2) z) c
    (fun z => (Finset.sum_apply z R₁ fun γ => NG.rt D.host.E D.R.nV γ ((M μ (j.1 + 1) k1 k2).real f')).symm.trans
      (congrFun ((hsum _ _ hfix).trans hc) z)) x
end GlobalTheory.InertTransport
