-- Prove2me | solution 1 for GlobalTheory.StripBorel.mem_of_strip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:48:27.269075+00:00
-- url     : https://prove2.me/submissions/2d4839a6-f78c-490e-93bf-c2422b616257

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_StripBorel_smul_mt_mul_of_fin
import Theorems.hex_e3.hex_ef.Thm_GlobalTheory_StripBorel_smul_mem_Qset
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_82.hex_da.Thm_GlobalTheory_AdelicSplit_adelic_split
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_ec.hex_d7.Thm_GlobalTheory_Mem_AnisoQuotient_mt_mul
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.StripBorel
variable {D : D7}
namespace GlobalTheory.StripBorel
theorem _root_.solution (W : HSp D) {ρ : ℕ} {C : Set (GA D W)} (hCinf : C ⊆ GinfC W) {X : Mx D W.rank ρ} {Y : Mx D ρ W.rank}
    (hYX : Y ⬝ X = 1) (h : GA D W) (u : GL (Fin ρ) (AE D)) (hu : u ∈ UX D ρ) (hh : h ∈ strip W (Rgrp W X) C) :
    mt W h⁻¹ ⬝ (X ⬝ u.1) ∈ Sset W C X Y := by
  have hcomm := (GlobalTheory.AdelicSplit.adelic_split D W).2.2.1
  obtain ⟨r, hr, c, hc, b, hb, rfl⟩ := hh
  obtain ⟨v, hv, hrv⟩ := (Rgrp W X).inv_mem hr
  refine ⟨c, hc, ?_⟩
  have hcI : c ∈ GinfC W := hCinf hc
  have e1 : c * (r * c * b)⁻¹ = b⁻¹ * r⁻¹ := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, ← _root_.mul_assoc,
      (show Commute c b from hcomm c hcI b hb).inv_right.eq, _root_.mul_assoc, mul_inv_cancel_left]
  rw [← Matrix.mul_assoc, ← mt_mul, e1, mt_mul, Matrix.mul_assoc, smul_mt_mul_of_fin (inv_mem hb), ← Matrix.mul_assoc, hrv,
    Matrix.mul_assoc, ← Units.val_mul]
  exact smul_mem_Qset hYX _ (mul_mem hv hu)
end GlobalTheory.StripBorel
