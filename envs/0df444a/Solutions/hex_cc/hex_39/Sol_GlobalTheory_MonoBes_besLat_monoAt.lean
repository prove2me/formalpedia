-- Prove2me | solution 1 for GlobalTheory.MonoBes.besLat_monoAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:06:20.952228+00:00
-- url     : https://prove2.me/submissions/a12535d1-dfc7-4ecc-b78f-645ec82c71a8

import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsNormalFr
import Definitions.hex_d8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitLatMonoId
import Definitions.hex_a6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GoodPositionSplitLinesReadCompletionsAtPlace
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RatMulVecSec
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_83.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittProjAnisotropicMulVecLeviEq
import Definitions.hex_82.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsTameFinitePlaceHermitianAll
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_c1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselLatticeSplitsAlongWittNormalFrames
import Theorems.hex_34.hex_25.Thm_GlobalTheory_MonoBes_ne_zero_of_val
import Theorems.hex_8f.hex_cd.Thm_GlobalTheory_MonoBes_val_xi
import Theorems.hex_a3.hex_f4.Thm_GlobalTheory_MonoBes_latV_eq_of_frame
import Theorems.hex_e3.hex_c2.Thm_GlobalTheory_MonoBes_intIn_splitL
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_04.hex_ef.Thm_Formalism_L2_DIV_DivTied3_ofSplit
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_8f.hex_40.Thm_GlobalTheory_LocCongr_monoAt_congr
import Theorems.hex_ec.hex_e2.Thm_GlobalTheory_LocMod_Witness_exists_core
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_23.hex_02.Thm_GlobalTheory_SeeSaw_SplitLat_isSelfDualC_splitL
import Theorems.hex_31.hex_33.Thm_GlobalTheory_SeeSaw_SplitLat_monoAt_splitL
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_86.hex_33.Thm_GlobalTheory_WeilTieCompare_exists_core
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MonoBes
theorem _root_.solution : ∀ {D : D7} (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ {a : XGeo D} (y : YRat a) {βT : GL (Fin D.sp.X'.rank) (Lev.EAf D)} {PP : Pl D.host.E} (l : LocX a βT PP) (FY : FYFam l) (sc : ℕ → l.k), IsNormalFr l y FY sc → (∀ j, j ≤ D.R.m → (a.x j).Is) → ∀ (N : ∀ j, GlobalTheory.FinPl.Lat (Yc D j)) (M : ∀ j ρ (h : j + 2 * ρ + 2 = D.R.m), GlobalTheory.FinPl.Lat (y.bes j ρ h).V₀), (∀ j, j < D.R.m → IsSelfDualC (Yc D j) (N j)) → (∀ j c (hc : j + c = l.s + 1), IntIn l.q (Yc D j) (FY j c hc) (N j)) → (∀ j ρ h, IsSelfDualC (y.bes j ρ h).V₀ (M j ρ h)) → (∀ j ρ h (hj : j ≤ l.s + 1) (F₀ : Frame l.k ((y.bes j ρ h).lev (a.x j).vol).V₀.rank (XIx (Fin D.R.k) (Fin D.R.t) j ⊕ Unit)), (ofSplit l.q).IsCoreFrame ((y.bes j ρ h).lev (a.x j).vol) (sc j) (l.FX j hj) F₀ → IntIn l.q _ F₀ (M j ρ h)) → ∀ j ρ (h : j + 2 * ρ + 2 = D.R.m), GlobalTheory.FinPl.MonoAt ((y.bes j ρ h).lev (a.x j).vol).d (N j) (M j ρ h) (PP.under (𝓞 D.host.F)) := by
  intro D ψ hψ a y βT PP l FY sc hN hx N M hsdN hIntN hsdM hIntM j ρ h
  have hs := l.hs
  have hj : j ≤ l.s + 1 := by omega
  have hc : j + (2 * ρ + 1) = l.s + 1 := by omega
  have hjm : j < D.R.m := by omega
  have hsc := hN.1 j
  have hxi := GlobalTheory.MonoBes.val_xi l.q l.unit
  have hhz := hN.2.2.1 j ρ h
  have hB := hN.2.2.2.1 j ρ h (2 * ρ + 1) hc
  obtain ⟨F₀, hF₀⟩ := GlobalTheory.LocMod.Witness.exists_core (ofSplit l.q) ((y.bes j ρ h).lev (a.x j).vol)
    (GlobalTheory.MonoBes.ne_zero_of_val hsc) (l.FX j hj)
  have hM₀ := hIntM j ρ h hj F₀ hF₀
  have hL' := GlobalTheory.SeeSaw.SplitLat.isSelfDualC_splitL ((y.bes j ρ h).lev (a.x j).vol).d (fun _ => one_ne_zero) (hsdM j ρ h)
  have hint := GlobalTheory.MonoBes.intIn_splitL l.q ((y.bes j ρ h).lev (a.x j).vol) (sc j) (l.FX j hj) F₀ (FY j (2 * ρ + 1) hc)
    (M j ρ h) hsc hxi hhz hF₀ hB hM₀
  have heq := GlobalTheory.MonoBes.latV_eq_of_frame l.q (hsdN j hjm) hL' (FY j _ hc) (hIntN j _ hc) hint
  rw [← l.under]
  exact GlobalTheory.LocCongr.monoAt_congr heq.symm rfl
    (GlobalTheory.SeeSaw.SplitLat.monoAt_splitL ((y.bes j ρ h).lev (a.x j).vol).d (M j ρ h) _ l.q.v)
end GlobalTheory.MonoBes
