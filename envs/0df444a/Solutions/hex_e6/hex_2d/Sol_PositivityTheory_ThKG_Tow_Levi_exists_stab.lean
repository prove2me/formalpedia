-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.Levi.exists_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:16:49.475747+00:00
-- url     : https://prove2.me/submissions/922d3e28-b2e6-4ee7-a7d4-f376833f157f

import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_41.hex_40.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PolDense
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
import Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
import Theorems.hex_fe.hex_17.Thm_PositivityTheory_ThKG_Tow_Levi_exists_loc
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_5d.Thm_PositivityTheory_ThKG_Tow_Levi_ad_ext
import Theorems.hex_6a.hex_b8.Thm_PositivityTheory_ThKG_Tow_Levi_exists_inf
import Theorems.hex_2c.hex_b6.Thm_PositivityTheory_ThKG_Tow_Levi_exists_lift
import Theorems.hex_8a.hex_ee.Thm_PositivityTheory_ThKG_Tow_Levi_iso_map_piInf
import Theorems.hex_25.hex_26.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_cA
import Theorems.hex_ab.hex_1d.Thm_PositivityTheory_ThKG_Tow_Levi_piInf_incl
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
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H : Plane E d d₁} {i₀ i₁ r s : ℕ}
namespace PositivityTheory.ThKG.Tow.Levi
theorem _root_.solution (hB : B.IsGood σ) (hW : W.IsSkew σ B r s) (hH : H.IsAdapted σ B W W₁ i₀ i₁) (x : UA σ W.J) :
    ∃ (p : UA σ W.J) (t : (AE F E)ˣ), mat p *ᵥ incV F H.x = t.1 • incV F H.x ∧ p⁻¹ * x ∈ PositivityTheory.ThKEnd.FinK σ B W := by
  have hσ := hB.cm
  have one : ∀ {S : Type} [CommRing S] (f : AE F E →+* S), (1 : Matrix (Fin d) (Fin d) (AE F E)).map f = 1 := fun f =>
    Matrix.map_one _ (map_zero _) (map_one _)
  choose p p' t ht h1 h2 h3 h4 using fun w => exists_loc hB hW hH w (g := (mat x).map (piInf (B.emb w)))
    (g' := (mat x⁻¹).map (piInf (B.emb w)))
    (by rw [← Matrix.map_mul, show mat x * mat x⁻¹ = 1 from x.1.mul_inv, one])
    (by
      rw [← iso_map_piInf (fun τ z => piInf_cA hσ τ z), show (mat x)ᵀ * incM F W.J * (mat x).map (cA σ) = incM F W.J from x.2]
      exact Matrix.ext fun i j => piInf_incl _ _)
  obtain ⟨q, q1, q2⟩ := exists_lift hσ B.emb W.J p p' h1 h2
  obtain ⟨a, a1, a2⟩ := exists_inf hσ B.emb t
  obtain ⟨b, b1, b2⟩ := exists_inf hσ B.emb fun w => (t w)⁻¹
  have hab : a * b = 1 := ad_ext hσ B.emb (fun w => by rw [map_mul, a1, b1, mul_inv_cancel₀ (ht w), map_one])
    fun v => by rw [map_mul, a2, b2, mul_one, map_one]
  refine ⟨q, ⟨a, b, hab, (mul_comm _ _).trans hab⟩, funext fun i => ad_ext hσ B.emb (fun w => ?_) fun v => ?_, fun w => ?_⟩
  · have e : piInf (B.emb w) ∘ incV F H.x = fun i => (B.emb w).1 (H.x i) := funext fun i => piInf_incl _ _
    rw [RingHom.map_mulVec, q1, e, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, a1]
    exact congrArg _ (congrFun e i).symm
  · rw [RingHom.map_mulVec, q2, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, a2, one_mul]
    rfl
  · have e : (mat q⁻¹).map (piInf (B.emb w)) = p' w := by
      have e1 : (mat q⁻¹).map (piInf (B.emb w)) * p w = 1 := by
        rw [← q1, ← Matrix.map_mul, show mat q⁻¹ * mat q = 1 from q.1.inv_mul, one]
      exact left_inv_eq_right_inv e1 (h1 w)
    rw [show mat (q⁻¹ * x) = mat q⁻¹ * mat x from rfl, Matrix.map_mul, e]
    exact h4 w
end PositivityTheory.ThKG.Tow.Levi
