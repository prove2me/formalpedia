-- Prove2me | solution 1 for GlobalTheory.ConeSmallMeas.continuous_ht
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:42:17.40339+00:00
-- url     : https://prove2.me/submissions/b2041117-375d-45ee-9972-d6874248d725

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConeRepresentatives
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Theorems.hex_82.hex_96.Thm_GlobalTheory_ConeSmallMeas_localPart_spec
import Theorems.hex_bc.hex_55.Thm_GlobalTheory_ConeSmallMeas_continuous_lP
import Theorems.hex_88.hex_c0.Thm_GlobalTheory_ConeSmallMeas_isClosed_lineStab
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_Doubling_continuous_absE
import Theorems.hex_29.hex_bb.Thm_GlobalTheory_Doubling_continuous_of_prod
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_07.hex_9f.Thm_GlobalTheory_LeviModulus_topUA
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ConeSmallMeas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ConeSmallMeas
theorem _root_.solution (K : Subgroup (UA σ J)) (hK : IsCompact (K : Set (UA σ J))) (x : Fin n → E) (hf : UA σ J → ℝ)
    (hiw : GlobalTheory.ConeSmall.IsIwaHt K x hf)
    (hdec : ∀ g, ∃ (p k : UA σ J) (l : (AE F E)ˣ), k ∈ K ∧ mat p *ᵥ incV F x = l.1 • incV F x ∧ g = p * k) :
    Continuous hf := by
  haveI := (GlobalTheory.LeviModulus.topUA σ J).1
  by_cases hx : ∃ i, x i ≠ 0
  · obtain ⟨i, hxi⟩ := hx
    refine GlobalTheory.Doubling.continuous_of_prod (K := K) (P := lineStab σ J x) (isClosed_lineStab x hxi) hK ?_ ?_
    · intro g
      obtain ⟨p, k, l, hk, hl, rfl⟩ := hdec g
      exact ⟨⟨p, l, hl⟩, k, hk, rfl⟩
    · have e : (fun y : lineStab σ J x × K => hf (y.1.1 * y.2.1)) =
          fun y => ((absE F E (lP x hxi y.1) : ℝ≥0) : ℝ) := funext fun y =>
        hiw y.1.1 y.2.1 (lP x hxi y.1) y.2.2 (localPart_spec x hxi y.1)
      rw [e]
      exact NNReal.continuous_coe.comp (GlobalTheory.Doubling.continuous_absE.comp ((continuous_lP x hxi).comp continuous_fst))
  · push_neg at hx
    have hw : incV F x = 0 := funext fun i => by rw [incV, hx i, map_zero, Pi.zero_apply]
    have e : hf = fun _ => 1 := funext fun g => by
      have := hiw g 1 1 (one_mem K) (by rw [hw, Matrix.mulVec_zero, smul_zero])
      rw [mul_one, map_one] at this
      exact this.trans NNReal.coe_one
    rw [e]
    exact continuous_const
end GlobalTheory.ConeSmallMeas
