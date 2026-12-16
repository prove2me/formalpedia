-- Prove2me | solution 1 for GlobalTheory.CompHS.FinFr.wedgeNrm_le_of_wedgeNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:01:33.10161+00:00
-- url     : https://prove2.me/submissions/c2376f90-caa0-45d8-a73f-607e80717ba7

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFrameAfterExtIffAnd
import Definitions.hex_dd.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModuliPointIntegralFrameAfterFiniteExtension
import Definitions.hex_40.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFrameExtensionOfRankZeroSignature
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Theorems.hex_3f.hex_0e.Thm_GlobalTheory_CompHS_FinFr_abs_eq_rpow
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ba.hex_93.Thm_GlobalTheory_FlagTan_KSIso_wedgeOrd_eq
import Theorems.hex_4a.hex_fb.Thm_GlobalTheory_FlagTan_ramIdx_spec
import Theorems.hex_2c.hex_05.Thm_GlobalTheory_FlagTan_wedgeNorm_le_iff
import Theorems.hex_4d.hex_de.Thm_GlobalTheory_FlagTan_wedgeOrd_eq
import Theorems.hex_fb.hex_5d.Thm_GlobalTheory_FlagTan_wedgeOrd_ne_bot_iff
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open NumberField IsDedekindDomain TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.FlagTan
open scoped ENNReal Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {K : Type} [Field K] [NumberField K]
variable [Algebra c.F K] {y : FrPt Xo c K} {v : FinitePlace K} (F : FinFr y v)
open GlobalTheory.CompHS.FinFr
namespace GlobalTheory.CompHS.FinFr
theorem _root_.solution {ι : Type} [Fintype ι] {s : ι → RulK Xo c K} {p : ℕ} (hp : 1 < p)
    (h : (p : F.T.V) ∈ IsLocalRing.maximalIdeal F.T.V) {b : ℝ}
    (hb : wedgeNorm (psiSet H) p F.φ F.pt s ≤ ENNReal.ofReal ((p : ℝ) ^ b)) :
    F.wedgeNrm s ≤ ENNReal.ofReal (v (p : K) ^ (-b)) := by
  have hp0 : p ≠ 0 := by omega
  rw [wedgeNorm_le_iff hp, wedgeOrd_vp] at hb
  have hne := ((EReal.bot_lt_coe _).trans_le hb).ne'
  obtain ⟨w, ⟨o, d, hd, -⟩, -⟩ := wedgeOrd_ne_bot_iff.1 hne
  have key : ∀ o d, IsWedgeVal (psiSet H) o F.φ F.pt.1 s d → _ = nval F.T.V (ramIdx F.T p) d :=
    fun o d hd => wedgeOrd_eq hne ⟨o, d, hd, rfl⟩
  have hr : ((ramIdx F.T p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ramIdx_spec hp0 h).1.ne'
  have hu : ∃! w, IsWedgeOrd (psiSet H) F.e F.φ F.pt s w := ⟨_, ⟨o, d, hd, rfl⟩, by
    rintro _ ⟨o', d', hd', rfl⟩
    have e := (key o' d' hd').symm.trans (key o d hd)
    unfold nval at e ⊢
    split_ifs at e ⊢ with h₁ h₂ h₂
    · rfl
    · exact absurd e (EReal.top_ne_coe _)
    · exact absurd e (EReal.coe_ne_top _)
    · rw [(div_left_inj' hr).1 (EReal.coe_injective e)]⟩
  rw [wedgeNrm, wedgeOrd_eq (wedgeOrd_ne_bot_iff.2 hu) ⟨o, d, hd, rfl⟩, ← ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h0 : d = 0
  · rw [h0, map_zero]; positivity
  rw [key o d hd, nval_of_ne h0] at hb
  obtain ⟨e₁, e₂⟩ := F.abs_eq_rpow hp0 h (nval_of_ne h0)
  rw [e₁]
  exact Real.rpow_le_rpow_of_exponent_ge (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hp0)) e₂.le
    (EReal.coe_le_coe_iff.1 hb)
end GlobalTheory.CompHS.FinFr
