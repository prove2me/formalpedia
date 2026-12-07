-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.pureFac_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:44.801357+00:00
-- url     : https://prove2.me/submissions/2f4ae798-77a8-4cb0-ad48-39ac2ecdb158

import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PureSt
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_a0.hex_3c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ActsRhoFin
import Theorems.hex_6c.hex_1e.Thm_PositivityTheory_ThKG_Loc_Cone_opF_eq
import Theorems.hex_0a.hex_96.Thm_PositivityTheory_ThKG_Loc_Cone_opI_eq
import Theorems.hex_ae.hex_62.Thm_PositivityTheory_ThKG_Loc_Cone_acts_comp
import Theorems.hex_6d.hex_2a.Thm_PositivityTheory_ThKG_Loc_Cone_pure_zero
import Theorems.hex_60.hex_a9.Thm_PositivityTheory_ThKG_Loc_Cone_acts_rho_fin
import Theorems.hex_a8.hex_01.Thm_PositivityTheory_ThKG_Loc_Cone_acts_rho_inf
import Theorems.hex_13.hex_2d.Thm_PositivityTheory_ThKG_Loc_Cone_om_pres
import Theorems.hex_9c.hex_c6.Thm_PositivityTheory_ThKG_Loc_Cone_om_pure
import Theorems.hex_2d.hex_b0.Thm_PositivityTheory_ThKG_Loc_Cone_part_shift
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_98.hex_1d.Thm_GlobalTheory_TensUniq_eq_of_tens_eq
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ca.hex_a9.Thm_PositivityTheory_ThKG_Loc_Cone_IsPartU_eq
import Theorems.hex_72.hex_a4.Thm_PositivityTheory_ThKG_Loc_Cone_at_idem
import Theorems.hex_f1.hex_05.Thm_PositivityTheory_ThKG_Loc_Cone_partU_real_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (hA : ActsEx) (hO : ArchOp) (hU : ArchUniq) (hV : VacFixX) (hS : VacShift) (hPS : PositivityTheory.Mix.PureSt) : PureFac := by
  intro F E _ _ _ _ _ σ B n d n₁ d₁ X W X₁ W₁ M M₁ H H' e u ei ev hC hE K hK χX χW om r s r' s' hP T u1 u2 f φ hSB hT k hk l ki kf li lf
    hki hkf hli hlf
  obtain rfl := hki.eq real_mul_self
  have hkf' : ∀ v, kf v = partU (idem_mul_self v) k := fun v => (hkf v).eq _
  have one : (1 : UA σ W.J) ∈ UAt σ W (evI F) := fun u _ => by
    show u • (mat (1 : UA σ W.J) - 1) = 0
    rw [show mat (1 : UA σ W.J) = 1 from rfl, sub_self, smul_zero]
  obtain ⟨Ti, hTi, -⟩ := hO F E σ B n d X W M χX χW om r s r' s' hP _ (partU_real_mem k) 1 one
  obtain ⟨φ₁, h₁, hvac, eq⟩ := om_pure hA hV hP hK T u1 u2 f (Ti f) φ hSB hT hk (hTi.2 f)
  have std : ∀ᶠ v in cofinite, φ₁ v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1 := by
    filter_upwards [hP.good.std, T.eventually_cofinite_notMem] with v a b using (hvac v b).trans a
  obtain ⟨⟨g, hg⟩, hp⟩ := hPS F B.ψ hC.base.std _ (M.co.e (u l)) (Ti f)
  obtain ⟨std2, eq2⟩ := hp φ₁ std
  set φ₂ : ∀ v : Pl F, Fl F v n d := fun v => schr (PositivityTheory.KCo.psiV B.ψ v) (PositivityTheory.KCo.locW v (M.co.e (u l))) (φ₁ v) with hφ₂
  have a2 : ∀ v, Acts (evFin F v) (M.co.rho B.ψ (idem F v • u l)) (φ₁ v) (φ₂ v) := fun v => acts_rho_fin M.co B.ψ v (u l) (φ₁ v)
  have sb2 : ∀ v, φ₂ v ∈ SB _ := fun v => by
    obtain ⟨ξ, hξ, -⟩ := (hA F E σ B n d X W M χX χW om r s r' s' hP v).2.1 _ (at_idem v (u l)) (φ₁ v) (h₁ v).1
    rw [GlobalTheory.TensUniq.eq_of_tens_eq v (φ₁ v) (φ₂ v) ξ (h₁ v).1 fun r hr => (a2 v r hr).symm.trans (hξ.2 r hr)]
    exact hξ.1
  have ev2 : ∀ᶠ v in cofinite, φ₂ v = M.vac v := by
    filter_upwards [hP.good.std, std2] with v a b using b.trans a.symm
  have e3 : e (M.co.rho B.ψ (u l) (om (k, 1) (pure f φ))) = pure (ei g) fun v => ev v (φ₂ v) := by
    rw [eq, ← hE.pure g φ₂ sb2 ev2]
    exact congrArg e (eq2 g hg)
  have off : ∀ v ∉ T, ev v (φ₂ v) = if idem F v • u l ∈ latAtV X W v then M₁.vac v else 0 := fun v hv => by
    rw [← hS F E σ B n d n₁ d₁ X W X₁ W₁ M M₁ H H' e u ei ev hC hE v l,
      opF_eq (hP.good.vac v).1 (sb2 v) (hvac v hv ▸ a2 v)]
  rw [e3]
  split_ifs with hall
  · rw [one_smul, part_shift hC real_mul_self hli,
      opI_eq hU (acts_comp (om_pres hP _) (hTi.2 f) (acts_rho_inf M.co hC.base.std (u l) hg))]
    congr 1
    funext v
    split_ifs with hv
    · rw [part_shift hC (idem_mul_self v) (hlf v), hkf' v, opF_eq (hSB v) (sb2 v) (acts_comp (om_pres hP _) (h₁ v).2 (a2 v))]
    · rw [off v hv, if_pos (hall v hv)]
  · push Not at hall
    obtain ⟨v, hv, hn⟩ := hall
    rw [zero_smul]
    refine pure_zero _ _ ?_ v (by rw [off v hv, if_neg hn])
    filter_upwards [ev2, hC.good₁.std] with t a b
    rw [a, (hE.vac t).1, b]
end PositivityTheory.ThKG.Loc.Cone
