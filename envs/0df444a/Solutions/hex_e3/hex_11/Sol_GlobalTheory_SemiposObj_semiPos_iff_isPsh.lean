-- Prove2me | solution 1 for GlobalTheory.SemiposObj.semiPos_iff_isPsh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:45:44.65494+00:00
-- url     : https://prove2.me/submissions/b3627802-9737-4e34-899a-5f7c596a9916

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_4a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricSmoothPshIffPotentialPshStatement
import Definitions.hex_2e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetricLocalPotentialExistsStatement
import Definitions.hex_ee.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveIffPlurisubharmonic
import Theorems.hex_dd.hex_02.Thm_GlobalTheory_SemiposObj_isPsh_iff_leviAt
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_ChernLevineNirenberg_step
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_55.hex_8a.Thm_GlobalTheory_PotSmoothPsh_isPsh_iff_leviAt
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_c6.hex_e5.Thm_GlobalTheory_T_combined_metric_local_potential_exists
import Theorems.hex_91.hex_87.Thm_GlobalTheory_T_metric_smooth_psh_iff_potential_psh
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.ShFam
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SemiposObj
namespace GlobalTheory.SemiposObj
theorem _root_.solution {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e} (I : ManIs M Y)
    (he : e = Y.dim) {ι : Type} [Fintype ι] (Mb : Adl (cxSt F) Y) (ρ : ι → Adl (cxSt F) Y) (t : ι → ℝ)
    (g : ∀ σ, Pts Y σ → ℝ) (P : M.Pot) (hc : IsComb Mb ρ t g) (hP : ∀ a, IsPotential (M.A a) (P a))
    (hg : ∀ a, (M.A a).Smooth fun z => g (I.ε a) (I.pt a z))
    (hQ : ∀ a, ∃ Q : ι → LocPot (M.X a), (∀ i, IsPot (I.pt a) ((ρ i).m (I.ε a)) (Q i) ∧ IsPotential (M.A a) (Q i)) ∧
      ∀ j, ∀ y ∈ ((M.A a).chart j).target, ∀ w, leviAt (M.A a) (P a) j y w =
        ∑ i, t i / (((ρ i).n : ℕ) : ℝ) * leviAt (M.A a) (Q i) j y w +
          leviAt (M.A a) (LocPot.ofFun fun z => g (I.ε a) (I.pt a z)) j y w) :
    Mb.SemiPos ↔ ∀ a, IsPsh (M.A a) (P a) := by
  have step : ∀ a, (cxSt F).mSmooth Y (I.ε a) Mb.D (Mb.m (I.ε a)) ∧
      ((cxSt F).mPsh Y (I.ε a) Mb.D (Mb.m (I.ε a)) 0 ↔ IsPsh (M.A a) (P a)) := by
    intro a
    obtain ⟨Q, hQp, hQl⟩ := hQ a
    obtain ⟨QM, h1, h2, h3⟩ := GlobalTheory.T.combined_metric_local_potential_exists F Y e M I ι Mb ρ t g a Q hc hQp (hg a)
    obtain ⟨hs, hiff⟩ := GlobalTheory.T.metric_smooth_psh_iff_potential_psh F Y e M I he Mb.D a (Mb.m (I.ε a)) QM h1 h2
    refine ⟨hs, hiff.trans ?_⟩
    rw [isPsh_iff_leviAt h2, isPsh_iff_leviAt (hP a)]
    have hn : (0 : ℝ) < ((Mb.n : ℕ) : ℝ) := Nat.cast_pos.2 Mb.n.pos
    refine forall_congr' fun j => forall₂_congr fun y hy => forall_congr' fun w => ?_
    rw [h3 j y hy w, ← hQl j y hy w]
    exact mul_nonneg_iff_of_pos_left hn
  constructor
  · intro h a
    exact (step a).2.1 (h (I.ε a)).2
  · intro h σ
    obtain ⟨a, rfl⟩ := I.ε.surjective σ
    exact ⟨(step a).1, (step a).2.2 (h a)⟩
end GlobalTheory.SemiposObj
