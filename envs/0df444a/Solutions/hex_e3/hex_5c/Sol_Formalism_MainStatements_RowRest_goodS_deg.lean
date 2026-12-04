-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.goodS_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:25:04.495574+00:00
-- url     : https://prove2.me/submissions/10754680-7055-4e7e-9a54-c7ed7f0fe821

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_4b.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBChainG
import Definitions.hex_27.hex_90.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_StepThmBPinnedCOfN
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_1a.hex_6a.Thm_Formalism_FourierDecayAlt_P_S3dx6_fdeg_of_schur
import Theorems.hex_a7.hex_0c.Thm_Formalism_L2_SG_LocWSOf_isBesselMapSm_smul
import Theorems.hex_bf.hex_e4.Thm_Formalism_L2_SG_Pf_Choice_fdegHpk_tr
import Theorems.hex_5b.hex_c2.Thm_Formalism_L2_SG_Pf_GoodS_finrank_pos
import Theorems.hex_bc.hex_43.Thm_Formalism_L2_SG_Pf_GoodS_l2SG_const_smul
import Theorems.hex_12.hex_35.Thm_Formalism_L2_SG_Pf_GoodS_l2SG_phiOf_ne_zero_and_lt_infty
import Theorems.hex_4c.hex_c2.Thm_Formalism_L2_SG_Pf_GoodS_v0_ne
import Theorems.hex_64.hex_36.Thm_Formalism_L2_SG_Pf_RowDictPf_fdeg_of_schur
import Theorems.hex_f7.hex_f8.Thm_Formalism_L2_SG_Pf_RowDictPf_isFdeg_smul
import Theorems.hex_dd.hex_61.Thm_Formalism_L2_SG_Pf_RowDictPf_schur_orthogonality_discrete_series
import Theorems.hex_eb.hex_ff.Thm_Formalism_L2_SG_Pf_WuDec_lowSmoothSK
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_SG_Pf_dsTr
import Theorems.hex_e0.hex_74.Thm_Formalism_L2_SG_Pf_isLowUnitH_base_vector
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_1b.hex_d7.Thm_Formalism_MainNotions_DiscreteSeriesWeylDimension_isFdeg_smul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_86.hex_2f.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_cast
import Theorems.hex_52.hex_44.Thm_Formalism_MainNotions_S_Inh_amp_isHCParam_lamD
import Theorems.hex_3c.hex_30.Thm_Formalism_MainNotions_S_Inh_obj_cayleyU_rows
import Theorems.hex_1e.hex_17.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_l2SG_const_smul
import Theorems.hex_26.hex_1c.Thm_P2M_Formalism_L2_SG_Pf_Choice_n_eq__f352f3dbb958
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_9e.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_isFdeg_smul
import Theorems.hex_91.hex_ac.Thm_WlocSk_l2SG_const_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Pf.MainEqCut Formalism.L2.SG.Pf.BDat Formalism.L2.SG.ThmBUseR
  Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDatR Formalism.L2.SG.Pf.GoodS Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainStatements.RowRest
theorem _root_.solution {X : HidaSetting D} {θ : ℝ} {C : Choice X θ} (hLF : LocFactor C) (hB : WuBessel C) (u u' : D.what₂.Word)
    (τ : D.what₂.Tau) : ∃ d : ℝ, GoodS D (lamD D τ) (AN hB u u' (fun _ => d) τ) := by
  have hsm := WuDec.lowSmoothSK (dsTr C τ) (isLowUnitH_base_vector C τ)
  have hLu := l2SG_phiOf_ne_zero_and_lt_infty C hLF hB u τ
  have hLu' := l2SG_phiOf_ne_zero_and_lt_infty C hLF hB u' τ
  set v := vOf X τ
  have hd : (0 : ℝ) < Module.finrank ℂ (X.Vloc u v) := by exact_mod_cast finrank_pos u v
  have hd' : (0 : ℝ) < Module.finrank ℂ (X.Vloc u' v) := by exact_mod_cast finrank_pos u' v
  have hL : 0 < (l2SG (C.nuS u τ) (phiOf hB u τ)).toReal := ENNReal.toReal_pos hLu.1 hLu.2.ne
  have hL' : 0 < (l2SG (C.nuS u' τ) (phiOf hB u' τ)).toReal := ENNReal.toReal_pos hLu'.1 hLu'.2.ne
  have hc : 0 < cOf hB u τ := div_pos hL hd
  obtain ⟨P, hP⟩ := Formalism.MainNotions.S.Inh.obj_cayleyU_rows D
  have hε : ∀ i, epsSH D.R i = X.B.I.ε v (Fin.cast (Choice.n_eq' X).symm i) := fun i => by
    rw [X.eps_eq]; exact congrArg (epsS D.R) (Fin.ext rfl)
  have hF := Choice.fdegHpk_tr (Choice.n_eq' X) (X.B.I.ε v) (epsSH D.R) hε (X.B.σ v) (X.ds v).2.2.1
    (Formalism.L2.SG.Pf.RowDictPf.fdeg_of_schur X Formalism.L2.SG.Pf.RowDictPf.schur_orthogonality_discrete_series v)
    (C.Q τ) (C.Qi τ) (C.isT τ).2.1 (C.isT τ).2.2.1 P hP
  have hF2 := Formalism.L2.SG.Pf.RowDictPf.isFdeg_smul (D.s.cdScale_pos _ (epsSH D.R)) hF
  refine ⟨_, Formalism.MainNotions.S.Inh.amp_isHCParam_lamD D τ, Formalism.L2.SG.Pf.dsTr C τ, (hB u τ).choose_spec.1,
    isBesselMapSm_smul _ (hB u' τ).choose_spec.1, hsm, v0_ne C τ, C.y_low τ, hc, ?_, ?_, P, hP.1, hF2⟩
  · show l2SG (C.nuS u τ) (phiOf hB u τ) = ENNReal.ofReal (cOf hB u τ * Module.finrank ℂ (X.Vloc u v))
    rw [Formalism.L2.SG.LocWSOf.cOf, div_mul_cancel₀ _ hd.ne', ENNReal.ofReal_toReal hLu.2.ne]
  · show l2SG (C.nuS u' τ) (fun m => sclOf hB u u' τ • phiOf hB u' τ m) =
      ENNReal.ofReal (cOf hB u τ * Module.finrank ℂ (X.Vloc u' v))
    rw [l2SG_const_smul, sclOf]
    set a := cOf hB u τ * (Module.finrank ℂ (X.Vloc u' v) : ℝ) / (l2SG (C.nuS u' τ) (phiOf hB u' τ)).toReal
      with ha
    have ha0 : 0 ≤ a := div_nonneg (mul_nonneg hc.le hd'.le) hL'.le
    have hnorm : (‖((Real.sqrt a : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal a := by
      rw [← enorm_eq_nnnorm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ha0]
    rw [hnorm, ← ENNReal.ofReal_toReal hLu'.2.ne, ← ENNReal.ofReal_mul ha0, ha, div_mul_cancel₀ _ hL'.ne']
end Formalism.MainStatements.RowRest
