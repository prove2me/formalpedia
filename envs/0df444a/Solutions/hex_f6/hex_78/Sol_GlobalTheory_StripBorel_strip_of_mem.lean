-- Prove2me | solution 1 for GlobalTheory.StripBorel.strip_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:48:12.268722+00:00
-- url     : https://prove2.me/submissions/1e3f228c-8c8f-4d61-b616-7c73f13a41d4

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_14.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPart
import Theorems.hex_a6.hex_80.Thm_GlobalTheory_StripBorel_smul_mt_mul_of_fin
import Theorems.hex_05.hex_de.Thm_GlobalTheory_StripBorel_mem_Rgrp_of
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_82.hex_da.Thm_GlobalTheory_AdelicSplit_adelic_split
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ec.hex_d7.Thm_GlobalTheory_Mem_AnisoQuotient_mt_mul
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    (h : GA D W) (u : GL (Fin ρ) (AE D)) (hu : u ∈ UX D ρ) (hS : mt W h⁻¹ ⬝ (X ⬝ u.1) ∈ Sset W C X Y) :
    h ∈ strip W (Rgrp W X) C := by
  have hcomm := (GlobalTheory.AdelicSplit.adelic_split D W).2.2.1
  obtain ⟨c, hc, hQ⟩ := hS
  obtain ⟨sp, hsp⟩ := (GlobalTheory.AdelicSplit.adelic_split D W).2.2.2.1
  obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ GinfC W, ∃ b ∈ GfC W, h = a * b :=
    ⟨(sp.symm h).1.1, (sp.symm h).1.2, (sp.symm h).2.1, (sp.symm h).2.2, by rw [← hsp, sp.apply_symm_apply]⟩
  have hcI : c ∈ GinfC W := hCinf hc
  have hq : c * a⁻¹ ∈ GinfC W := mul_mem hcI (inv_mem ha)
  have e2 : c * (a * b)⁻¹ = b⁻¹ * (c * a⁻¹) := by
    rw [_root_.mul_inv_rev, ← _root_.mul_assoc, (show Commute c b from hcomm c hcI b hb).inv_right.eq, _root_.mul_assoc]
  have hw : eInf D • (mt W c ⬝ (mt W (a * b)⁻¹ ⬝ (X ⬝ u.1))) = eInf D • (mt W (c * a⁻¹) ⬝ X ⬝ u.1) := by
    rw [← Matrix.mul_assoc, ← mt_mul, e2, mt_mul, Matrix.mul_assoc, smul_mt_mul_of_fin (inv_mem hb), Matrix.mul_assoc]
  rw [hw] at hQ
  have hqR : c * a⁻¹ ∈ Rgrp W X := mem_Rgrp_of W hq u hu hQ
  refine ⟨(c * a⁻¹)⁻¹, inv_mem hqR, c, hc, b, hb, ?_⟩
  rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
end GlobalTheory.StripBorel
