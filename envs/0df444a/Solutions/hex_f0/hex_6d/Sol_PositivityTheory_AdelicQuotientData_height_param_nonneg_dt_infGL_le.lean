-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_param_nonneg.dt_infGL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:38:51.959883+00:00
-- url     : https://prove2.me/submissions/f856c5c2-e9b8-4f52-9496-e62b0654d081

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_a7.hex_0e.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_dt_infGL_prod
import Theorems.hex_4c.hex_4d.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_det_norm_le_factorial
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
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
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.height_param_nonneg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace PositivityTheory.AdelicQuotientData.height_param_nonneg
theorem _root_.solution (x : GL (Fin k) (Cinf E)) (T : ℝ) (hT : ‖(Matrix.of.symm x.val : LieI (InfinitePlace E) k)‖ ≤ T) :
    Dt (infGL E k x) ≤ (k.factorial : ℝ) ^ (2 * Fintype.card (InfinitePlace E)) *
      T ^ (k * (2 * Fintype.card (InfinitePlace E))) := by
  rw [dt_infGL_prod]
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hT
  have e : (∏ _w : InfinitePlace E, ((k.factorial : ℝ) * T ^ k) ^ 2) =
      (((k.factorial : ℝ) * T ^ k) ^ 2) ^ Fintype.card (InfinitePlace E) := by
    rw [Finset.prod_const, Finset.card_univ]
  have h1 : (∏ w : InfinitePlace E, ‖((GeneralLinearGroup.det x : (Cinf E)ˣ) : Cinf E) w‖ ^ w.mult) ≤
      ∏ _w : InfinitePlace E, ((k.factorial : ℝ) * T ^ k) ^ 2 := by
    refine Finset.prod_le_prod (fun w _ => by positivity) fun w _ => ?_
    rw [IsTotallyComplex.mult_eq]
    refine pow_le_pow_left₀ (norm_nonneg _) ((det_norm_le_factorial x w).trans ?_) 2
    gcongr
  refine h1.trans (le_of_eq ?_)
  rw [e]
  generalize Fintype.card (InfinitePlace E) = d
  rw [← pow_mul, mul_pow, ← pow_mul]
end PositivityTheory.AdelicQuotientData.height_param_nonneg
