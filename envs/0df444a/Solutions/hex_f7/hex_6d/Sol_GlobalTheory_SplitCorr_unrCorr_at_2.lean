-- Prove2me | solution 2 for GlobalTheory.SplitCorr.unrCorr_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:40:49.345482+00:00
-- url     : https://prove2.me/submissions/367dbe5b-01fe-46f0-80ff-0ff7cdf3b928

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_ee.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuaMatchingConjugatePrime
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftTransferHeckePolySplitPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_a8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceUniformiserIdeleValueUnramifiedChar
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_48.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOfMemPartW
import Theorems.hex_e9.hex_eb.Thm_GlobalTheory_SplitCorr_params_eq
import Theorems.hex_4c.hex_5a.Thm_GlobalTheory_SplitCorr_match_pos
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_SplitCorr_param_split
import Theorems.hex_0d.hex_cb.Thm_GlobalTheory_SplitCorr_thF_match
import Theorems.hex_ea.hex_35.Thm_GlobalTheory_SplitCorr_not_mem_badPl
import Theorems.hex_90.hex_c9.Thm_GlobalTheory_SplitCorr_eig_part
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8d.hex_10.Thm_GlobalTheory_DefLiftHecke_thF_match
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_4f.hex_9f.Thm_GlobalTheory_GoodPrimes_good_primes
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_LFun_qV_ne_zero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_cd.hex_c1.Thm_GlobalTheory_ThetaPrimeHecke_unrPl_mul_inv
import Theorems.hex_59.hex_74.Thm_GlobalTheory_UnrOffLevels_unrPl_of_good
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory GlobalTheory.SplitCorr
open GlobalTheory.Hk3 GlobalTheory.LFun
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.SplitCorr
theorem _root_.solution (hC : Core R F) (i : Fin D.R.m) (t : T)
    (h : Pl D.host.E → (List ℤ →₀ ℂ) → Module.End ℂ (R.HV i t).H) (hh : IsOpsV R i t h) (s c : Sys D) (y : (R.HV i t).H)
    (hy : IsEigV R i t h s y) (h0 : R.thF i t y ≠ 0) (hc : R.thF i t y ∈ partW R i t c) (B B' : Fam D.host.E)
    (hB : IsSysParamD D (GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars.badPl R t) (Vc D i).rank s B)
    (hB' : IsSysParamD D (GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars.badPl R t) D.R.r c B') (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : Good R t w)
    (hne : Formalism.DivisionValues.conjPl w ≠ w) :
    (B w).map (fun a : ℂˣ => (a : ℂ)) =
      (B' w).map (fun a : ℂˣ => ((a * valV R i t w * (valW R i t w)⁻¹ : ℂˣ) : ℂ)) +
        str (Ideal.absNorm w.asIdeal) (valV R i t w : ℂ) D.R.t := by
  have hWr : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
  have hV : (Vc D i).rank = (Wc D i).rank + D.R.t := by
    rw [hWr]
    exact D.sp.V_rank _ (Nat.le_add_left _ _) i.2
  rw [← hWr] at hB'
  obtain ⟨hs, b1, b2⟩ := param_split rfl hne (hB _ (not_mem_badPl hw) w rfl)
  obtain ⟨-, b1', b2'⟩ := param_split rfl hne (hB' _ (not_mem_badPl hw) w rfl)
  have hw' := ((GlobalTheory.GoodPrimes.good_primes R F hC.lev).2.1 t w hw).2.1
  obtain ⟨u1, u2⟩ := GlobalTheory.UnrOffLevels.unrPl_of_good R F hC.lev t _ hw
  obtain ⟨u1', u2'⟩ := GlobalTheory.UnrOffLevels.unrPl_of_good R F hC.lev t _ hw'
  have u3 := u2 ((i : ℕ) + 1) (Nat.le_add_left _ _) i.2
  have u3' := u2' ((i : ℕ) + 1) (Nat.le_add_left _ _) i.2
  obtain ⟨hfix, hlab, hM⟩ := match_pos (hC.thP.ωP i t) hs hne u3 (GlobalTheory.ThetaPrimeHecke.unrPl_mul_inv u3 u1) u3'
    (GlobalTheory.ThetaPrimeHecke.unrPl_mul_inv u3' u1') hV
  refine params_eq (q := Ideal.absNorm w.asIdeal) (qV_ne_zero w) (b1.trans hV) b1' _ _ fun k hk => ?_
  rw [← hV] at hk ⊢
  have e1 := thF_match hC i t hw hfix (hM k hk) (hh w hw _ y)
  have e2 := ((congrArg (R.thF i t) (hy w _ hw (hlab _ k hk))).trans ((R.thF i t).map_smul _ _)).symm.trans e1
  have e3 := eig_part hC i t hw h0 hc _ (fun j => dualLab (splitLab (Wc D i).rank j)) _ e2
    fun j hj => hlab _ j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  refine (b2 k hk).symm.trans (e3.trans (Finset.sum_congr rfl fun j hj => ?_))
  rw [b2' j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  rfl
end GlobalTheory.SplitCorr
