-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.kinv_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:45:19.719789+00:00
-- url     : https://prove2.me/submissions/ffed628c-0a3b-469d-b068-a184f75a8a4c

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_91.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_of
import Theorems.hex_25.hex_f3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_avg_norm_sq
import Theorems.hex_bf.hex_44.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_sigmaFinite_quot
import Theorems.hex_08.hex_89.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kp_one
import Theorems.hex_66.hex_c8.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kp_mul
import Theorems.hex_e8.hex_da.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kp_mem
import Theorems.hex_a0.hex_64.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_kp
import Theorems.hex_d7.hex_f6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Fu_meas
import Theorems.hex_7a.hex_1a.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Fu_on
import Theorems.hex_d8.hex_10.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Fu_leftS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f0.hex_f1.Thm_Formalism_MainNotions_BesselShellMomentBounds_ofReal_norm_sq
import Theorems.hex_d2.hex_03.Thm_Formalism_MainNotions_BesselShellMomentBounds_quot_conc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f3.hex_60.Thm_Formalism_MainNotions_S_Pv_Frames_UH_mul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  {ε : Fin (2 * r + k + 1) → Bool} {P : Mx k r} {σ : Mx k r → (H →L[ℂ] H)}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (hQ : QuotRightInv) (hLS : LALeftS) (hRK : LARightK) (hP : IsCayleyU k r ε P)
    (hσ : IsURepOn (UH (Hpk k r)) σ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z) (c : ℂ)
    {π : Mx k r → (Wp →L[ℂ] Wp)} (hπ : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {B : H → Wp}
    (hB : IsBesselMapSm z (psi k r z c) σ π B) {μG μS νq : Measure (Mt k r)} (hG : IsHaarOn (UH (Hpk k r)) μG)
    (hS : IsHaarOn (Sset k r z) μS) (hq : IsQuotMeas μG μS νq) (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS0 : S ≠ ⊥)
    (hst : IsKStableOn ε (fun g => σ (P⁻¹ * g * P)) S)
    (hirr : ∀ S' : Submodule ℂ H, S' ≤ S → IsKStableOn ε (fun g => σ (P⁻¹ * g * P)) S' → S' = ⊥ ∨ S' = S)
    (hsm : ∀ u ∈ S, IsSmoothVec (k := k) (r := r) σ u) {Φ : (Fin (r + 1) → ℝ) → ENNReal} (hΦ : Measurable Φ) :
    ∃ C : ENNReal, ∀ u ∈ S,
      ∫⁻ x, Φ (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (Matrix.of x) u)‖₊ : ENNReal) ^ 2 ∂νq =
        ENNReal.ofReal (‖u‖ ^ 2) * C := by
  have hnt : Nontrivial S := (Submodule.nontrivial_iff_ne_bot).2 hS0
  have h1 : rhoS P σ S hst 1 = 1 := by
    ext u
    show σ (kp P 1) u = u
    rw [kp_one hP, hσ.1.1]; rfl
  have hm : ∀ a b, rhoS P σ S hst (a * b) = (rhoS P σ S hst a).comp (rhoS P σ S hst b) := by
    intro a b
    ext u
    show σ (kp P (a * b)) u = σ (kp P a) (σ (kp P b) u)
    rw [kp_mul hP, hσ.1.2 _ (kp_mem hP a).1 _ (kp_mem hP b).1]; rfl
  have hiso : ∀ g v, ‖rhoS P σ S hst g v‖ = ‖v‖ := by
    intro g v
    show ‖σ (kp P g) v‖ = ‖(v : H)‖
    exact hσ.2.1 _ (kp_mem hP g).1 v
  have hc : ∀ v, Continuous fun g => rhoS P σ S hst g v := by
    intro v
    refine continuous_induced_rng.2 ?_
    exact (hσ.2.2 (v : H)).comp_continuous continuous_kp (fun κ => (kp_mem hP κ).1)
  have hirr' : ∀ S' : Submodule ℂ S, (∀ g, ∀ v ∈ S', rhoS P σ S hst g v ∈ S') → S' = ⊥ ∨ S' = ⊤ := by
    intro S' hS'
    have hstab : IsKStableOn ε (fun g => σ (P⁻¹ * g * P)) (S'.map S.subtype) := by
      rintro g hg _ ⟨v, hv, rfl⟩
      have hgr : g ∈ Set.range (fun κ : Formalism.REAL.KG ε => Formalism.REAL.toMK κ) := by rw [Formalism.REAL.range_toMK]; exact hg
      obtain ⟨κ, rfl⟩ := hgr
      exact ⟨rhoS P σ S hst κ v, hS' κ v hv, rfl⟩
    rcases hirr _ (Submodule.map_subtype_le S S') hstab with h | h
    · left
      rw [Submodule.eq_bot_iff]
      intro v hv
      have : (v : H) ∈ S'.map S.subtype := ⟨v, hv, rfl⟩
      rw [h] at this
      exact Subtype.ext (by simpa using this)
    · right
      rw [Submodule.eq_top_iff']
      intro v
      have : (v : H) ∈ S'.map S.subtype := by rw [h]; exact v.2
      obtain ⟨v', hv', e⟩ := this
      have : v' = v := Subtype.ext e
      rwa [← this]
  obtain ⟨d, hd, hav⟩ := avg_norm_sq (μ := Formalism.REAL.muK ε) (ρ := rhoS P σ S hst) h1 hm hiso hc hirr'
  have : SigmaFinite μG := hG.1
  have : SigmaFinite μS := hS.1
  have hσf : SigmaFinite νq := sigmaFinite_quot μG μS νq hS.2.1 hq
  have hconc := Formalism.MainNotions.BesselShellMomentBounds.quot_conc z μG μS νq hG hS hq
  have hae : ∀ᵐ x ∂νq, Matrix.of x ∈ UH (Hpk k r) := by rw [ae_iff]; exact hconc
  refine ⟨∫⁻ x, Φ (fun a => lA k r z (Matrix.of x) a) *
    ENNReal.ofReal ((∑ j, ‖B (σ (Matrix.of x) (stdOrthonormalBasis ℂ S j : H))‖ ^ 2) / d) ∂νq, ?_⟩
  intro u hu
  have hus := hsm u hu
  have E0 : ∫⁻ x, Φ (fun a => lA k r z (Matrix.of x) a) * (‖B (σ (Matrix.of x) u)‖₊ : ENNReal) ^ 2 ∂νq =
      ∫⁻ x, Fu σ z B Φ u x ∂νq := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [Fu_on z B Φ u x hx, Formalism.MainNotions.BesselShellMomentBounds.ofReal_norm_sq]
  have hFm := Fu_meas hσ hB hus hΦ
  have E1 : ∀ κ : Formalism.REAL.KG ε, ∫⁻ x, Fu σ z B Φ u (fun i j => (Matrix.of x * kp P κ) i j) ∂νq =
      ∫⁻ x, Fu σ z B Φ u x ∂νq := fun κ =>
    hQ k r z μG μS νq hz hT hG hS hq (kp P κ) (kp_mem hP κ).1 _ hFm (Fu_leftS hLS hσ hz c hπ hB Φ hus)
  have E2 : ∫⁻ x, Fu σ z B Φ u x ∂νq =
      ∫⁻ x, ∫⁻ κ, Fu σ z B Φ u (fun i j => (Matrix.of x * kp P κ) i j) ∂(Formalism.REAL.muK ε) ∂νq := by
    have e : ∫⁻ x, Fu σ z B Φ u x ∂νq =
        ∫⁻ κ, ∫⁻ x, Fu σ z B Φ u (fun i j => (Matrix.of x * kp P κ) i j) ∂νq ∂(Formalism.REAL.muK ε) := by
      simp_rw [E1]
      rw [lintegral_const, measure_univ, mul_one]
    rw [e]
    refine lintegral_lintegral_swap ?_
    have hcm : Continuous (fun p : Formalism.REAL.KG ε × Mt k r => ((Matrix.of p.2 : Mx k r) * kp P p.1)) :=
      (continuous_of.comp continuous_snd).matrix_mul (continuous_kp.comp continuous_fst)
    have hcm' : Continuous (fun p : Formalism.REAL.KG ε × Mt k r => (fun i j => (Matrix.of p.2 * kp P p.1) i j : Mt k r)) := hcm
    exact (hFm.comp hcm'.measurable).aemeasurable
  have E3 : ∀ x : Mt k r, Matrix.of x ∈ UH (Hpk k r) →
      ∫⁻ κ, Fu σ z B Φ u (fun i j => (Matrix.of x * kp P κ) i j) ∂(Formalism.REAL.muK ε) =
        ENNReal.ofReal (‖u‖ ^ 2) * (Φ (fun a => lA k r z (Matrix.of x) a) *
          ENNReal.ofReal ((∑ j, ‖B (σ (Matrix.of x) (stdOrthonormalBasis ℂ S j : H))‖ ^ 2) / d)) := by
    intro x hx
    obtain ⟨hint, hval⟩ := hav Wp (Tx hσ hB S hsm (Matrix.of x) hx) ⟨u, hu⟩
    have e1 : ∀ κ : Formalism.REAL.KG ε, Fu σ z B Φ u (fun i j => (Matrix.of x * kp P κ) i j) =
        Φ (fun a => lA k r z (Matrix.of x) a) *
          ENNReal.ofReal (‖Tx hσ hB S hsm (Matrix.of x) hx (rhoS P σ S hst κ ⟨u, hu⟩)‖ ^ 2) := by
      intro κ
      have hxk : Matrix.of (fun i j => (Matrix.of x * kp P κ) i j) ∈ UH (Hpk k r) := UH_mul hx (kp_mem hP κ).1
      rw [Fu_on z B Φ u _ hxk]
      have e0 : (Matrix.of (fun i j => (Matrix.of x * kp P κ) i j) : Mx k r) = Matrix.of x * kp P κ := rfl
      rw [e0]
      have e2 : (fun a => lA k r z (Matrix.of x * kp P κ) a) = fun a => lA k r z (Matrix.of x) a :=
        funext fun a => hRK k r z (kp P κ) (kp_mem hP κ) _ hx a
      rw [e2, hσ.1.2 _ hx _ (kp_mem hP κ).1]
      rfl
    simp_rw [e1]
    rw [lintegral_const_mul'' _ hint.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun κ => by positivity), hval]
    have e3 : ‖(⟨u, hu⟩ : S)‖ = ‖u‖ := rfl
    have e4 : ∀ j, Tx hσ hB S hsm (Matrix.of x) hx (stdOrthonormalBasis ℂ S j) =
        B (σ (Matrix.of x) (stdOrthonormalBasis ℂ S j : H)) := fun _ => rfl
    simp_rw [e3, e4]
    rw [div_mul_eq_mul_div, mul_div_assoc, ENNReal.ofReal_mul (by positivity)]
    ring
  rw [E0, E2]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  exact E3 x hx
end Formalism.MainNotions.LowestKTypeMultiplicity
