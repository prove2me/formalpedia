-- Prove2me | solution 1 for GlobalTheory.RowGood.fix_of_lifts_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:05:54.016708+00:00
-- url     : https://prove2.me/submissions/52f63533-b609-4286-9bbd-0227077e5eb7

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_9a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorEqGoodIdempotentTypePlaces
import Theorems.hex_43.hex_89.Thm_GlobalTheory_RowGood_asAlgebraHom_eq_sum
import Theorems.hex_44.hex_16.Thm_GlobalTheory_RowGood_exists_act
import Theorems.hex_51.hex_af.Thm_GlobalTheory_RowGood_levChi_flag
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_68.hex_6a.Thm_Formalism_IndefR_Lev_level_action_spec
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_7a.hex_1d.Thm_GlobalTheory_GLp_OneLabel_asAlgebraHom_eq_sum
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.TypeRec GlobalTheory.TypeVec
attribute [local instance] GlobalTheory.TypeRec.factG Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RowGood
namespace GlobalTheory.RowGood
theorem _root_.solution {D : D7} {s : ∀ k : Fin 2, D.nd.PlG k → SplitPlace D.host.E}
    {j : ∀ k v, ℚ_[D.host.g k] ≃+* (s k v).v.adicCompletion (maximalRealSubfield D.host.E)}
    {V : HSp D} {Sp : D.what₂.Tau → _} (P : principalLevelFrame.RowPsi V D.R.r) (M : Mult.DSModel V Sp) (β : GL (Fin V.rank) (EAf D))
    (L : LevDat D.host.E ℂ V.rank) (hs : L.s = 0) (hQ : L.Q = ∅) (φ : GAf D.host.E D.R.r →* GAf D.host.E D.R.r)
    (ρ : Representation ℂ (G0g D.nd) (KFix D s j ((principalLevelFrame.actM P M).comp φ)))
    (hρ : ∀ k v y x, IsLiftAt (s k v) (j k v) y x → ∀ z,
      ((ρ (GlobalTheory.GoodTypes.facHom D k v (GlobalTheory.GLp.red (D.host.g k) D.R.r y)) z : KFix D s j ((principalLevelFrame.actM P M).comp φ)) :
        Mult.MMap M) = ((principalLevelFrame.actM P M).comp φ) x z)
    {G : Type} [Group G] [Fintype G] (eG : G ≃* G0 L.Pg L.r) (c : G → ℂ) (cG : G0 L.Pg L.r ≃* G0g D.nd)
    (e : MonoidAlgebra ℂ (G0g D.nd)) (hc : ∀ g, e.coeff (cG (eG g)) = c g)
    (hl : ∀ k v y x, IsLiftAt (s k v) (j k v) y x →
      IsLevelLift V β L (cG.symm (GlobalTheory.GoodTypes.facHom D k v (GlobalTheory.GLp.red (D.host.g k) D.R.r y))) (P.ψ (φ x)))
    (Tm : Mult.MMap M) (hK : Tm ∈ KFix D s j ((principalLevelFrame.actM P M).comp φ))
    (hty : ∀ v, HasType V β (flag1L L) (Tm v)) (hfix : Mult.postOn M (gaL V β L eG c) Tm = Tm) :
    ρ.asAlgebraHom e ⟨Tm, hK⟩ = ⟨Tm, hK⟩ := by
  have key := exists_act ((principalLevelFrame.actM P M).comp φ) ρ hρ (fun a x => IsLevelLift V β L (cG.symm a) (P.ψ (φ x)))
    (by
      refine ⟨P.into _, ?_, ?_⟩
      · rw [map_one φ, map_one P.ψ, map_one (finE V)]; exact one_mem _
      · rw [map_one φ, map_one P.ψ, map_one (finE V), rTup_one, map_one])
    (fun a x b y hx hy => by
      refine ⟨P.into _, ?_, ?_⟩
      · rw [map_mul φ, map_mul P.ψ, map_mul (finE V)]; exact mul_mem hx.2.1 hy.2.1
      · rw [map_mul φ, map_mul P.ψ, map_mul (finE V), rTup_mul hx.2.1 hy.2.1, hx.2.2, hy.2.2, map_mul])
    hl
  apply Subtype.ext
  rw [asAlgebraHom_eq_sum ρ (eG.trans cG).toEquiv, Submodule.coe_sum]
  apply MultilinearMap.ext
  intro v
  funext h
  have h1 : (∑ g : G, c g • actL V β L (eG g)) (Tm v) h = Tm v h :=
    congrFun (congrArg (fun U : Mult.MMap M => U v) hfix) h
  rw [LinearMap.sum_apply, Finset.sum_apply] at h1
  rw [MultilinearMap.sum_apply, Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) h1
  obtain ⟨x, hx, hx'⟩ := key (cG (eG g))
  rw [MulEquiv.symm_apply_apply] at hx
  have h2 := level_action_spec (hty v) ⟨_, hx⟩ _ hx h
  rw [levChi_flag hs hQ, inv_one, one_mul] at h2
  have e1 : (eG.trans cG).toEquiv g = cG (eG g) := rfl
  rw [e1, hc, Submodule.coe_smul, hx']
  exact congrArg (c g * ·) h2.symm
end GlobalTheory.RowGood
