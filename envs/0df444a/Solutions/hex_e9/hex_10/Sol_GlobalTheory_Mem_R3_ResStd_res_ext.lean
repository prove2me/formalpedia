-- Prove2me | solution 1 for GlobalTheory.Mem.R3.ResStd.res_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T07:33:52.427152+00:00
-- url     : https://prove2.me/submissions/5c48f8c1-b127-472d-925f-c9c809aa4bfe

import Mathlib
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_e2.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IntertwinersExistScalarUpdateInvariant
import Definitions.hex_f6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeoHalfUpd
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_15.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinksAnalyticHypothesesOfWeilRepHarishChandra
import Definitions.hex_b1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRowLiftFamilyOverColumnChoicesStatement
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_e1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstructionStartingChoicesOfFineAdelicData
import Theorems.hex_94.hex_f6.Thm_GlobalTheory_Mem_R3_ResStd_restrictAdelicDataTwistedPlaces_nonzeroIndexPlaces
import Theorems.hex_1b.hex_e2.Thm_GlobalTheory_Mem_R3_ResStd_of_diag
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.ResStd
open GlobalTheory.Mem.R3.ResEx
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {hX : B.fields.Ok} {Wt : Set B.places.Pl}
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.ResStd
theorem _root_.solution (z : Dat (w.st Z) w.I hX T Wt) (e : z.R.toRealDat.ExAt) {Wt' : Set B.places.Pl} (h : Wt' ⊆ Wt)
    (hc : ConjStable (w.st Z) Wt') : Ext z (res z e Wt' h hc) where
  H := HEq.rfl
  l := HEq.rfl
  c := HEq.rfl
  Dw := HEq.rfl
  Xo := HEq.rfl
  U := HEq.rfl
  V := HEq.rfl
  dict := HEq.rfl
  mu := HEq.rfl
  Kf := HEq.rfl
  cE := HEq.rfl
  chiW := HEq.rfl
  x₀ := HEq.rfl
  iota := HEq.rfl
  ψ := HEq.rfl
  θ := HEq.rfl
  βW := HEq.rfl
  βY := HEq.rfl
  nW := HEq.rfl
  βV := HEq.rfl
  ΛV := HEq.rfl
  ΛW := HEq.rfl
  Pg := HEq.rfl
  eG := HEq.rfl
  Sb := HEq.rfl
  BV i i' hi := by
    obtain rfl : i = i' := Fin.ext hi
    exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  MW i i' hi := by
    obtain rfl : i = i' := Fin.ext hi
    refine ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, fun φ φ' hφ => ?_⟩
    have hT : (type_of% φ') = (type_of% φ) := rfl
    have h2 : cast hT φ' = φ := (cast_eq_iff_heq).2 hφ
    subst h2
    exact HEq.rfl
  forms i i' hi φ φ' hφ k k' hk := by
    obtain rfl : i = i' := Fin.ext hi
    have hT : (type_of% φ') = (type_of% φ) := rfl
    have h2 : cast hT φ' = φ := (cast_eq_iff_heq).2 hφ
    subst h2
    have hN : (type_of% k') = (type_of% k) := rfl
    have hnn : (res z e Wt' h hc).R.nW i = z.R.nW i := rfl
    have h3 : cast hN k' = k := (cast_eq_iff_heq).2 ((Fin.heq_ext_iff hnn).2 hk.symm)
    subst h3
    rfl
  W1 v v' hv := by
    have e' : v = v' := (w.D Z).plEq.injective (HeightOneSpectrum.ext (Ideal.ext fun x => hv x x rfl))
    subst e'
    rw [restrictAdelicDataTwistedPlaces_nonzeroIndexPlaces]
  cV i i' hi := by
    obtain rfl : i = i' := Fin.ext hi
    exact ⟨HEq.rfl, HEq.rfl⟩
  pb := HEq.rfl
  ΛY := (HEq.refl z.R.ΛY)
  κ := by
    refine of_diag fun i => ⟨?_, ?_, ?_⟩
    · exact (HEq.refl (z.geo.κ i).aP)
    · exact (HEq.refl (z.geo.κ i).aM)
    · exact (Eq.refl (z.geo.κ i).n)
  ref := by
    refine of_diag fun i => ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (HEq.refl (z.R.vP i (mu0F (tuOf w.I (usedOf w.I T Wt)))))
    · exact (HEq.refl (z.R.HV i (mu0F (tuOf w.I (usedOf w.I T Wt)))))
    · exact (HEq.refl (z.R.thF i (mu0F (tuOf w.I (usedOf w.I T Wt)))))
    · exact (HEq.refl (z.R.thG i (mu0F (tuOf w.I (usedOf w.I T Wt)))))
    · exact (HEq.refl (z.R.νV i (mu0F (tuOf w.I (usedOf w.I T Wt)))))
    · exact (HEq.refl (z.R.fdV i (mu0F (tuOf w.I (usedOf w.I T Wt)))))
    · exact (HEq.refl (z.R.νW i))
    · exact (HEq.refl (z.R.fdW i))
  jL := by
    refine of_diag fun i => ?_
    intro ok ok' φ φ' hφ
    have hT : (type_of% φ') = (type_of% φ) := rfl
    have h2 : cast hT φ' = φ := Subtype.ext (funext fun d => Subtype.ext
      (MvPolynomial.map_injective _ (RingHom.injective _) (eq_of_heq (hφ d d HEq.rfl))))
    subst h2
    exact (by with_unfolding_all exact (HEq.refl (z.R.B.jL i (mu0F (X := B.fields) (tuOf w.I (usedOf w.I T Wt))) ((by with_unfolding_all exact ((Formalism.L2.Col.mtKGSD (Pr := B.primes w.px) B.wts w.I.Ch w.I.sel (mu0F (X := B.fields) (tuOf w.I (usedOf w.I T Wt))).1 ((i : ℕ) + 1)).res ok (cast hT φ') :)))) :))
end GlobalTheory.Mem.R3.ResStd
