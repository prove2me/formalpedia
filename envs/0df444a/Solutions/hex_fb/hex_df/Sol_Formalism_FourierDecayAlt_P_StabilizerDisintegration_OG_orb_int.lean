-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG.orb_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:00:12.45925+00:00
-- url     : https://prove2.me/submissions/eb0b16d8-9c4a-4d44-a9c9-92e5185933eb

import Definitions.hex_f3.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdRearrange
import Definitions.hex_b3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMUpper
import Definitions.hex_ae.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbJConvCpt
import Definitions.hex_56.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableCoordinateMap
import Theorems.hex_0f.hex_44.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OG_meas_Xi
import Theorems.hex_38.hex_bb.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OG_ae_good
import Theorems.hex_c2.hex_ec.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OG_nn_smul
import Theorems.hex_fd.hex_68.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OG_meas_actR
import Theorems.hex_d5.hex_df.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OG_comp_eq
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_9f.hex_02.Thm_Formalism_FourierDecayAlt_P_FlagGramRestriction_col_mul
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_a3.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_tau_N
import Theorems.hex_f2.hex_a5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_tau_N
import Theorems.hex_64.hex_51.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_upper_mem
import Theorems.hex_3b.hex_2c.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_ME_muSS_eq
import Theorems.hex_91.hex_b0.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_lowPH_UT
import Theorems.hex_04.hex_cc.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OF_emb_Tt
import Theorems.hex_fe.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OF_measM_rhoX
import Theorems.hex_b1.hex_ef.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OF_mp_Tt
import Theorems.hex_cf.hex_bb.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_col_mul
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.StabilizerDisintegration.OD Formalism.FourierDecayAlt.P.StabilizerDisintegration.MM
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable (S : B.RealPlaceData k r Wp Wq) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) {w : Equiv.Perm (Fin (r + 1))}
  {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0) (hZw : Zhat k r S.z S.z' γ = C2.monoP w d)
  (hpos : 0 < Gf k r S.z S.z' γ) (hrel : C6.IsRelevant S γ)
  (e : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT (r + 1) → ℂ)) (hemp : MeasurePreserving e volume volume)
  (he : ∀ p, G.upper (e p) = (lowS w p.1)ᴴ * (lowP w p.2)ᴴ)
  {μ0 μ0' : Measure (Mt k r)} (hμ0 : B.IsHaarOn (C2.N0set k r S.z) μ0)
  (hμ0' : B.IsHaarOn (C2.N0set k r S.z') μ0')
include hγ hd hZw hpos hrel hemp he hμ0 hμ0'
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
theorem _root_.solution [CompleteSpace Wp] {c1 c2 : NNReal} (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hN1 : S.μN = c1 • ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0).map
      (fun p => Matrix.of.symm (C2.tauM k r S.z (G.upper p.1) * Matrix.of p.2)))
    (hN2 : S.μN = c2 • ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0').map
      (fun p => Matrix.of.symm (C2.tauM k r S.z' (G.upper p.1) * Matrix.of p.2)))
    (F : B.Mat k r → (Wq →L[ℂ] Wp)) (θ : B.SS k r → ℝ) (hθ : D.IsNormCut S γ (D.muR S γ w) θ)
    (hint : Integrable (fun p => θ p • D.orbIntegrand S γ F p) S.μSS) :
    Integrable (fun q => D.orbIntegrand S γ F (Xi0 S w q)) (nuR S w μ0 μ0') ∧
      ∫ p, θ p • D.orbIntegrand S γ F p ∂S.μSS =
        ((c1 * c2 : NNReal) : ℝ) • ∫ q, D.orbIntegrand S γ F (Xi0 S w q) ∂(nuR S w μ0 μ0') := by
  haveI : IsFiniteMeasureOnCompacts S.μW := ⟨fun K hK => S.haarW.finite_compact K hK⟩
  haveI : IsFiniteMeasureOnCompacts S.μW' := ⟨fun K hK => S.haarW'.finite_compact K hK⟩
  haveI : IsFiniteMeasureOnCompacts μ0 := ⟨fun K hK => hμ0.finite_compact K hK⟩
  haveI : IsFiniteMeasureOnCompacts μ0' := ⟨fun K hK => hμ0'.finite_compact K hK⟩
  haveI t1 : SFinite S.μW := inferInstance
  haveI t2 : SFinite μ0 := inferInstance
  haveI t5 : SFinite S.μW' := inferInstance
  haveI t6 : SFinite μ0' := inferInstance
  haveI t7 : SFinite (nuR S w μ0 μ0') := by unfold nuR; infer_instance
  have hz : C2.StdZ k r S.z := ⟨S.z_mem, S.T_pos⟩
  have hz' : C2.StdZ k r S.z' := ⟨S.z'_mem, S.T'_pos⟩

  have nmul : ∀ a b : B.Mat k r, a ∈ Nset k r → b ∈ Nset k r → a * b ∈ Nset k r := by
    intro a b ha hb
    rw [WeylGroupFacts.nset_iff] at ha hb ⊢
    refine ⟨?_, WeylGroupFacts.col_mul ha.2 hb.2⟩
    have h1 : aᴴ * Hpk k r * a = Hpk k r := ha.1
    have h2 : bᴴ * Hpk k r * b = Hpk k r := hb.1
    show (a * b)ᴴ * Hpk k r * (a * b) = Hpk k r
    rw [Matrix.conjTranspose_mul]
    calc bᴴ * aᴴ * Hpk k r * (a * b) = bᴴ * (aᴴ * Hpk k r * a) * b := by simp only [Matrix.mul_assoc]
      _ = Hpk k r := by rw [h1, h2]
  have hrho : ∀ x : C2.Lstidx w → ℂ,
      D.rhoOfU S γ (Matrix.conjTranspose (C2.lowOf (fun q => q.1) x)) = rhoX S γ w x := fun x => rfl

  have hSS := ME.muSS_eq S w e hemp μ0 μ0' hμ0 hμ0' c1 c2 hN1 hN2
  have hc : ((c1 * c2 : NNReal) : ENNReal) ≠ 0 := by
    rw [ENNReal.coe_ne_zero]
    exact mul_ne_zero hc1.ne' hc2.ne'
  rw [hSS, nn_smul] at hint
  rw [hSS, nn_smul]
  have hint1 := (integrable_smul_measure hc ENNReal.coe_ne_top).1 hint
  have hXm : AEMeasurable (fun p : (C2.Lstidx w → ℂ) × RR k r w => Xi S w e p.1 p.2)
      ((volume : Measure (C2.Lstidx w → ℂ)).prod (nuR S w μ0 μ0')) := (meas_Xi S w e).aemeasurable
  have hint2 := (integrable_map_measure hint1.aestronglyMeasurable hXm).1 hint1
  have hgood : ∀ᵐ p ∂((volume : Measure (C2.Lstidx w → ℂ)).prod (nuR S w μ0 μ0')),
      θ (Xi S w e p.1 p.2) • D.orbIntegrand S γ F (Xi S w e p.1 p.2) = Hf S γ w θ F (Tt S γ w e p) := by
    have h := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (C2.Lstidx w → ℂ)))
      (ν := nuR S w μ0 μ0')).ae
      (p := fun q : RR k r w => Matrix.of q.1.1 ∈ UWset k r S.z ∧ Matrix.of q.1.2.2 ∈ C2.N0set k r S.z ∧
        Matrix.of q.2.1 ∈ UWset k r S.z' ∧ Matrix.of q.2.2.2 ∈ C2.N0set k r S.z') (ae_good S w hμ0 hμ0')
    filter_upwards [h] with p hp
    exact comp_eq S hγ hd hZw hpos hrel e he θ F p.1 p.2 hp.2.1.1 hp.2.2.2.1
  have hint3 : Integrable (fun p => Hf S γ w θ F (Tt S γ w e p))
      ((volume : Measure (C2.Lstidx w → ℂ)).prod (nuR S w μ0 μ0')) := hint2.congr hgood
  have hmp : MeasurePreserving (Tt S γ w e) ((volume : Measure (C2.Lstidx w → ℂ)).prod (nuR S w μ0 μ0'))
      ((volume : Measure (C2.Lstidx w → ℂ)).prod (nuR S w μ0 μ0')) := by
    apply OF.mp_Tt <;> assumption
  have hemb : MeasurableEmbedding (Tt S γ w e) := by
    apply OF.emb_Tt <;> assumption
  have hint4 : Integrable (Hf S γ w θ F) ((volume : Measure (C2.Lstidx w → ℂ)).prod (nuR S w μ0 μ0')) :=
    (hmp.integrable_comp_emb hemb).1 hint3
  have hI1 : ∫ p, θ (Xi S w e p.1 p.2) • D.orbIntegrand S γ F (Xi S w e p.1 p.2)
        ∂((volume : Measure (C2.Lstidx w → ℂ)).prod (nuR S w μ0 μ0')) =
      ∫ p, Hf S γ w θ F p ∂((volume : Measure (C2.Lstidx w → ℂ)).prod (nuR S w μ0 μ0')) := by
    rw [integral_congr_ae hgood]
    exact hmp.integral_comp hemb _

  have hcut : ∀ P : B.SS k r, S.inSS P →
      ∫ x, θ (C6.actR γ (rhoX S γ w x) P) ∂(volume : Measure (C2.Lstidx w → ℂ)) = 1 := by
    intro P hP
    have h1 := hθ.2.2 P hP
    have hφ : Measurable fun x : C2.Lstidx w → ℂ =>
        (Matrix.of.symm (D.rhoOfU S γ (Matrix.conjTranspose (C2.lowOf (fun q => q.1) x))) : Mt k r) := by
      simp only [hrho]
      have hm : MeasM fun t : C2.Lstidx w → ℂ => rhoX S γ w (id t) := by
        apply OF.measM_rhoX <;> first | exact measurable_id | assumption
      exact hm
    unfold D.muR at h1
    rw [integral_map (f := fun y : Mt k r => θ (C6.actR γ (Matrix.of y) P)) hφ.aemeasurable
      (hθ.1.comp (meas_actR γ P)).aestronglyMeasurable] at h1
    simpa only [hrho, Equiv.apply_symm_apply] using h1
  have hSSae : ∀ᵐ q ∂(nuR S w μ0 μ0'), S.inSS (Xi0 S w q) := by
    filter_upwards [ae_good S w hμ0 hμ0'] with q hq
    refine ⟨hq.1, ?_, hq.2.2.1, ?_⟩
    · exact nmul _ _ (A.tau_N hz (lowPH_UT _)) hq.2.1.1
    · exact nmul _ _ (A.tau_N hz' (HC.upper_mem _)) hq.2.2.2.1
  have hfib : ∀ᵐ q ∂(nuR S w μ0 μ0'),
      ∫ x, Hf S γ w θ F (x, q) ∂(volume : Measure (C2.Lstidx w → ℂ)) = D.orbIntegrand S γ F (Xi0 S w q) := by
    filter_upwards [hSSae] with q hq
    show ∫ x, θ (C6.actR γ (rhoX S γ w x) (Xi0 S w q)) • D.orbIntegrand S γ F (Xi0 S w q)
      ∂(volume : Measure (C2.Lstidx w → ℂ)) = D.orbIntegrand S γ F (Xi0 S w q)
    rw [integral_smul_const, hcut _ hq, one_smul]
  refine ⟨?_, ?_⟩
  · exact hint4.integral_prod_right.congr hfib
  · rw [integral_smul_measure, integral_map hXm hint1.aestronglyMeasurable, hI1, integral_prod_symm _ hint4,
      integral_congr_ae hfib, ENNReal.coe_toReal]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
