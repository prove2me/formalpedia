-- Prove2me | solution 1 for GlobalTheory.TopFlip.LinSmall.halves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:44:41.632263+00:00
-- url     : https://prove2.me/submissions/b1805638-239c-44b2-8f83-31de2a4a8eb6

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarFiniteTensorEqDatumSmallModel
import Definitions.hex_98.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergStableRelationOfVacua
import Definitions.hex_86.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridLocalTensorPlacesSplitIdempotentSum
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSumSelfDualExists
import Definitions.hex_ea.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerThetaDatumHeisenbergOriented
import Definitions.hex_be.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAddEquivSymplecticCoordsOrientedModel
import Definitions.hex_b8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeDvdAbsNormHalfDifferent
import Definitions.hex_08.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStandingTripleThetaSecond
import Theorems.hex_e2.hex_ad.Thm_GlobalTheory_TopFlip_LinSmall_ptB_smul
import Theorems.hex_71.hex_dd.Thm_GlobalTheory_TopFlip_LinSmall_ptB_symm
import Theorems.hex_f2.hex_8b.Thm_GlobalTheory_TopFlip_LinSmall_sympS_ptB
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_TopFlip_LinSmall_at_of_half
import Theorems.hex_3d.hex_c1.Thm_GlobalTheory_TopFlip_LinSmall_liftV_smul
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5c.hex_a7.Thm_GlobalTheory_BigDat_atPl_one_mul
import Theorems.hex_0c.hex_e7.Thm_GlobalTheory_BigDat_atW_atPl_ne
import Theorems.hex_34.hex_51.Thm_GlobalTheory_BigDat_atW_atPl_self
import Theorems.hex_59.hex_7c.Thm_GlobalTheory_BigDat_isHalf_smul_self
import Theorems.hex_8c.hex_9c.Thm_GlobalTheory_BigDat_map_infPart_of_isHalf
import Theorems.hex_fa.hex_dc.Thm_GlobalTheory_BigDat_smul_eq_zero_of_isHalf
import Theorems.hex_a0.hex_82.Thm_GlobalTheory_BigDat_smul_of_isHalf
import Theorems.hex_1d.hex_c2.Thm_GlobalTheory_BigDat_symplO_cA_smul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_65.hex_4c.Thm_GlobalTheory_LatVac_mem_of_char
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_b9.Thm_GlobalTheory_SmallDat_thetaS_rho
import Theorems.hex_cd.hex_71.Thm_GlobalTheory_SmallDat_thetaS_smul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_39.hex_42.Thm_PI_TermsAtPtFiniteW_LeviW_gram
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.LinSmall
open GlobalTheory.SmallDat (PtS IxS sympS thetaS heisS thetaS_rho thetaS_smul)
open GlobalTheory.BigDat (atW atW_atPl_self atW_atPl_ne atPl_one_mul symplO_cA_smul isHalf_smul_self
  smul_of_isHalf smul_eq_zero_of_isHalf map_infPart_of_isHalf)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (latAtV)
variable {D : D7} {T : Type} {L : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} {G : GridData L sc} {i j : ℕ}
namespace GlobalTheory.TopFlip.LinSmall
theorem _root_.solution (e : Num G i j) (Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j) (hW : Γ.V'.J = (-1 : D.host.E) • (spW₁ G i j).gram)
    (hWW : Γ.W.J = GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.skewGram (spV G i j) (spV₁ G i j) e) {ψ : AddChar (AF D.host.F) ℂ} (hstd : IsStdChar D ψ (-1))
    (hS : IsSelfDualC (spW₁ G i j) (G.Λ (.grid i j))) (hX : IsSelfDualC (spX G i j) (latX G i j)) (v : Pl D.host.F) {c : AE D}
    (hc : IsSplitIdem D c) (hsum : c + cA D c = algebraMap (AF D.host.F) (AE D) (GlobalTheory.LatVac.liftV v 1)) :
    (∀ u : PtS G i j, IsHalf (cA D c) (ptB e u) → At (evFin D.host.F v) u) ∧
    (∀ u : PtS G i j, IsHalf c (ptB e u) → At (evFin D.host.F v) u) ∧
    (∀ u : PtS G i j, At (evFin D.host.F v) u → ∃ x, IsHalf (cA D c) (ptB e x) ∧ ∃ y, IsHalf c (ptB e y) ∧ u = x + y) ∧
    (∀ x : PtS G i j, IsHalf (cA D c) (ptB e x) → (∀ y, At (evFin D.host.F v) y ∧ ptB e y ∈ homLatB G i j → IsHalf c (ptB e y) →
      ψ (sympS Γ x y) = 1) → At (evFin D.host.F v) x ∧ ptB e x ∈ homLatB G i j) ∧
    ∀ u : PtS G i j, IsHalf (cA D c) (ptB e (cA D c • u)) ∧
      (∀ y, IsHalf c (ptB e y) → sympS Γ u y = sympS Γ (cA D c • u) y) ∧
      (ptB e u ∈ homLatB G i j → ptB e (cA D c • u) ∈ homLatB G i j) := by
  obtain ⟨haa, hac, -⟩ := hc
  have hcc : cA D c * cA D c = cA D c := by rw [← RingHom.map_mul, haa]
  have hca : cA D c * c = 0 := by rw [mul_comm, hac]
  have ha1 : c * algebraMap (AF D.host.F) (AE D) (GlobalTheory.LatVac.liftV v 1) = c := by
    rw [← hsum, mul_add, haa, hac, add_zero]
  have hc1 : cA D c * algebraMap (AF D.host.F) (AE D) (GlobalTheory.LatVac.liftV v 1) = cA D c := by
    rw [← hsum, mul_add, hca, hcc, zero_add]
  have hfa : finPart D c ∈ intAE D := GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← map_mul, haa])
  have hfc : finPart D (cA D c) ∈ intAE D := GlobalTheory.AdIdem.idempotent_mem_intAE D _ (by rw [← map_mul, hcc])
  have hp : ∀ {b : AE D}, b * b = b → ∀ u : PtS G i j, IsHalf b (ptB e (b • u)) := fun hb u => by
    rw [ptB_smul]; exact isHalf_smul_self hb _
  have hs : ∀ x y : WO (spW₁ G i j) (spX G i j), symplO _ _ x (c • y) = symplO _ _ (cA D c • x) y := fun x y => by
    rw [← symplO_cA_smul, GlobalTheory.DualPairCheck.cA_cA]
  refine ⟨fun u hu => at_of_half e v hc1 hu, fun u hu => at_of_half e v ha1 hu, fun u hu =>
    ⟨_, hp hcc u, _, hp haa u, ?_⟩, fun x hx hψ => ⟨at_of_half e v hc1 hx, ?_⟩, fun u => ⟨hp hcc u, fun y hy => ?_, fun hu => ?_⟩⟩
  · rw [← add_smul, add_comm (cA D c), hsum, algebraMap_smul, liftV_smul hu]
  · refine GlobalTheory.LatVac.mem_of_char hstd hS hX (map_infPart_of_isHalf v hc1 hx) fun l hl => ?_
    have := hψ (c • (ptE e).symm l) ⟨at_of_half e v ha1 (hp haa _), by
      rw [ptB_smul, ptB_symm]; exact GlobalTheory.LatticeStable.smul_mem_latO D _ _ _ _ _ _ hfa l hl⟩ (hp haa _)
    rwa [sympS_ptB e Γ hW hWW, ptB_smul, ptB_symm, hs, smul_of_isHalf hx] at this
  · rw [sympS_ptB e Γ hW hWW, sympS_ptB e Γ hW hWW, ptB_smul, ← hs, smul_of_isHalf hy]
  · rw [ptB_smul]
    exact GlobalTheory.LatticeStable.smul_mem_latO D _ _ _ _ _ _ hfc _ hu
end GlobalTheory.TopFlip.LinSmall
