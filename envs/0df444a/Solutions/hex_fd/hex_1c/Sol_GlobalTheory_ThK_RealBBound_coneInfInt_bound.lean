-- Prove2me | solution 1 for GlobalTheory.ThK.RealBBound.coneInfInt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:06:28.679925+00:00
-- url     : https://prove2.me/submissions/029be3c8-c7b5-4ec4-9ac7-e2e0c642cbd9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_f3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartConfigBFirst
import Definitions.hex_bb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBTripleLocalZeta
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_2f.hex_19.Thm_GlobalTheory_ArchIdeleDecay_integrable_absE_pow_div
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_6e.hex_48.Thm_GlobalTheory_ConeArchBCont_locOpInf_unif_bound_of_weil
import Theorems.hex_08.hex_b4.Thm_GlobalTheory_ConeArchBCont_shift_decay_lin
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_39.hex_12.Thm_GlobalTheory_StabHaar_stabEx
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealBBound
open GlobalTheory.ConeArchBCont GlobalTheory.ArchUniq GlobalTheory.ConeArchB GlobalTheory.RealWeil GlobalTheory.IndLine GlobalTheory.ThK.RealB GlobalTheory.ConeSoB GlobalTheory.XTermDecay GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.EvZeroInf GlobalTheory.Published.Metaplectic
open scoped Classical
namespace GlobalTheory.ThK.RealBBound
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (_hKP : KP) (B : Base F E) {a b : ℕ} {G : Geo σ a (b + 2)} {G₁ : Geo σ a b} {H : Plane E (b + 2) b}
    {H' : Plane E (a + (b + 2)) (a + b)}, CfgB B G G₁ H H' →
    ∀ {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} {om₁ : Rep σ G₁.V G₁.W} {om₁' : Rep σ G₁.V' G₁.W},
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ {e' : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b)}, IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' →
    ∀ (ei' : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)))
      (ev' : ∀ v : Pl F, ((Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ) →ₗ[ℂ] (Fin b × Fin (a + b) → Fv F v) → ℂ),
    ei' ≠ 0 → (∀ v, ev' v (G.M'.vac v) = G₁.M'.vac v ∧
      (SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v)).map (ev' v) = SB (Fin b × Fin (a + b) → Fv F v)) →
    (∀ (f : SInf F (Fin (b + 2) × Fin (a + (b + 2)))) (φ : ∀ v : Pl F, (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v) → ℂ),
      (∀ v, φ v ∈ SB (Fin (b + 2) × Fin (a + (b + 2)) → Fv F v)) → (∀ᶠ v in cofinite, φ v = G.M'.vac v) →
      e' (pure f φ) = pure (ei' f) fun v => ev' v (φ v)) →
    ∀ {K : Subgroup (UA σ G.V'.J)}, IsStab B K →
    ∀ (μKI : Measure (KAt K (evI F))) (μI : Measure (idelesAt E (evI F))), IsNormK K (evI F) μKI → μI.IsHaarMeasure →
    ∀ (f : SInf F (Fin (b + 2) × Fin (a + (b + 2)))) (y : Fin b × Fin (a + b) → mixedEmbedding.mixedSpace F),
      ∃ g : idelesAt E (evI F) → ℝ, Integrable g μI ∧
        ∀ k ∈ KAt K (evI F), ∀ l : idelesAt E (evI F), ‖coneInfInt B G.M' om' ei' (shiftB σ H H') X.ν ((a - (b + 2)) / 2 + 1) f k l.1 y‖ ≤ g l := by
  intro F E _ _ _ _ _ σ hKP B a b G G₁ H H' hC X om om' om₁ om₁' hT hT₁ e' he ei' ev' _ hev hloc' K hK μKI μI _ hμ f y
  have hP : GlobalTheory.FunPr.Hypotheses₂ := hKP.base
  have hM := hT.geo.hM'
  have hψ := hT.base.std
  have hKc : IsCompact (K : Set (UA σ G.V'.J)) := by
    obtain ⟨K', _, _, hK', hc, -, -⟩ := GlobalTheory.StabHaar.stabEx hP F E σ B _ G.V' _ _ hT.base hT.geo.hV'
    rwa [show K = K' from Subgroup.ext fun g => (hK g).trans (hK' g).symm]
  have hSB : ∀ v, G.M'.vac v ∈ SB _ := fun v => (hM.vac v).1
  have hei : ∀ f, e' (pure f G.M'.vac) = pure (ei' f) G₁.M'.vac := fun f => by
    rw [hloc' f _ hSB (Eventually.of_forall fun _ => rfl)]
    exact congrArg _ (funext fun v => (hev v).1)
  set z := (a - (b + 2)) / 2 + 1 with hz
  obtain ⟨N, hN⟩ := GlobalTheory.ArchIdeleDecay.integrable_absE_pow_div F E σ B hT.base μI hμ z (by omega)
  obtain ⟨s, C₄, h4⟩ := shift_decay_lin hT.base hT.geo.hV' hC.hH hC.hH' hM hT₁.geo.hM' he hei 0 0 N
  obtain ⟨s', C₃, h3⟩ := locOpInf_unif_bound_of_weil hP G.M' hT.base.cm hψ hT.weil' (isCompact_KAt hKc (evI F))
    (fun k hk => hk.2) (fun k hk => inv_mem hk) s
  set q' := s'.sup (schwartzSeminormFamily ℂ (Fin (b + 2) × Fin (a + (b + 2)) → mixedEmbedding.mixedSpace F) ℂ)
  refine ⟨fun l => max C₄ 0 * max C₃ 0 * q' f * ((absE F E l.1 : ℝ) ^ z /
    (1 + ∑ w, ‖piInf (B.emb w) (l.1 : AE F E)‖) ^ N), hN.const_mul _, fun k hk l => ?_⟩
  set q := s.sup (schwartzSeminormFamily ℂ (Fin (b + 2) × Fin (a + (b + 2)) → mixedEmbedding.mixedSpace F) ℂ)
  set P : ℝ := (1 + ∑ w, ‖piInf (B.emb w) (l.1 : AE F E)‖) ^ N with hPdef
  have hP0 : 0 < P := pow_pos (by positivity) _
  have hn : ‖(X.ν l.1 : ℂ) * ((absE F E l.1 : ℝ) : ℂ) ^ z‖ = (absE F E l.1 : ℝ) ^ z := by
    rw [norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h4' := h4 (locOpInf (om' (k, 1)) f) l.1
  have h3' := h3 k hk f
  have hq0 : 0 ≤ q (locOpInf (om' (k, 1)) f) := apply_nonneg _ _
  have hq0' : 0 ≤ q' f := apply_nonneg _ _
  set S := ei' (locOpInf (G.M'.co.rho B.ψ (partInf F (shiftB σ H H' l.1))) (locOpInf (om' (k, 1)) f))
  set Y := SchwartzMap.seminorm ℂ 0 0 S
  have hY : Y ≤ max C₄ 0 * (max C₃ 0 * q' f) / P := by
    rw [le_div_iff₀ hP0, mul_comm]
    calc P * Y ≤ C₄ * q (locOpInf (om' (k, 1)) f) := h4'
      _ ≤ max C₄ 0 * q (locOpInf (om' (k, 1)) f) := mul_le_mul_of_nonneg_right (le_max_left _ _) hq0
      _ ≤ max C₄ 0 * (max C₃ 0 * q' f) := by
        refine mul_le_mul_of_nonneg_left (h3'.trans ?_) (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hq0'
  have e1 : coneInfInt B G.M' om' ei' (shiftB σ H H') X.ν z f k l.1 y =
      ((X.ν l.1 : ℂ) * ((absE F E l.1 : ℝ) : ℂ) ^ z) * S y := rfl
  have hA : 0 ≤ (absE F E l.1 : ℝ) ^ z := by positivity
  rw [e1, norm_mul, hn]
  calc (absE F E l.1 : ℝ) ^ z * ‖S y‖ ≤ (absE F E l.1 : ℝ) ^ z * Y :=
        mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ S y) hA
    _ ≤ (absE F E l.1 : ℝ) ^ z * (max C₄ 0 * (max C₃ 0 * q' f) / P) := mul_le_mul_of_nonneg_left hY hA
    _ = _ := by rw [hPdef]; field_simp
end GlobalTheory.ThK.RealBBound
