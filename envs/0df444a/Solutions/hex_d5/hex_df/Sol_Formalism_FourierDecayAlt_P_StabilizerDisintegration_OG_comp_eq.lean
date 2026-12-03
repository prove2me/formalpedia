-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG.comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:16:21.200783+00:00
-- url     : https://prove2.me/submissions/dabc66e3-19bb-4a41-b06d-6056ae30ce27

import Definitions.hex_f3.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingProdRearrange
import Definitions.hex_b3.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasMUpper
import Definitions.hex_ae.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbJConvCpt
import Definitions.hex_56.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurableCoordinateMap
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_9f.hex_02.Thm_Formalism_FourierDecayAlt_P_FlagGramRestriction_col_mul
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_a3.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_tau_N
import Theorems.hex_f2.hex_a5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_tau_N
import Theorems.hex_64.hex_51.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_upper_mem
import Theorems.hex_59.hex_a5.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_Xi_eq
import Theorems.hex_07.hex_ae.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_rhoX_spec
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_cf.hex_bb.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_col_mul
import Theorems.hex_55.hex_a3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_col_of_left_inv
import Theorems.hex_94.hex_cd.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_ell_mul
import Theorems.hex_0b.hex_2d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_nset_iff
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
include hγ hd hZw hpos hrel he
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
theorem _root_.solution (θ : B.SS k r → ℝ) (F : B.Mat k r → (Wq →L[ℂ] Wp)) (x : C2.Lstidx w → ℂ) (q : RR k r w)
    (hq1 : Matrix.of q.1.2.2 ∈ Nset k r) (hq2 : Matrix.of q.2.2.2 ∈ Nset k r) :
    θ (Xi S w e x q) • D.orbIntegrand S γ F (Xi S w e x q) = Hf S γ w θ F (Tt S γ w e (x, q)) := by
  have key : ∀ {ρ : B.Mat k r}, ρ ∈ C6.Rset γ → ∀ (p : B.SS k r), WeylGroupFacts.col k r (Matrix.of p.1.2) →
      WeylGroupFacts.col k r (Matrix.of p.2.2) → D.orbIntegrand S γ F (C6.actR γ ρ p) = D.orbIntegrand S γ F p := by
    intro ρ hρ p h1 h2
    have hψ := hrel.2 ρ hρ
    obtain ⟨hρN, hρ'N⟩ := hρ
    have cρ := ((WeylGroupFacts.nset_iff _).1 hρN).2
    have cρ' := ((WeylGroupFacts.nset_iff _).1 hρ'N).2
    have iρ : ρ⁻¹ * ρ = 1 := PI.PolynomialProperness.GN.inv_mul ((WeylGroupFacts.nset_iff _).1 hρN).1
    have iγ : γ * γ⁻¹ = 1 := Matrix.mul_nonsing_inv γ (Matrix.isUnit_det_of_left_inverse (PI.PolynomialProperness.GN.inv_mul hγ))
    have e1 := WeylGroupFacts.ell_mul S.z S.z_mem cρ h1
    have e2 := WeylGroupFacts.ell_mul S.z' S.z'_mem cρ' h2
    have hs : (Matrix.of p.1.1)⁻¹ * (ρ * Matrix.of p.1.2)⁻¹ * γ * (γ⁻¹ * ρ * γ * Matrix.of p.2.2) * Matrix.of p.2.1 =
        (Matrix.of p.1.1)⁻¹ * (Matrix.of p.1.2)⁻¹ * γ * Matrix.of p.2.2 * Matrix.of p.2.1 := by
      rw [Matrix.mul_inv_rev]
      calc _ = (Matrix.of p.1.1)⁻¹ * (Matrix.of p.1.2)⁻¹ * (ρ⁻¹ * (γ * γ⁻¹) * ρ) * γ * Matrix.of p.2.2 *
            Matrix.of p.2.1 := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [iγ, Matrix.mul_one, iρ, Matrix.mul_one]
    have hxi : B.xiTau S (1, 1) (C6.actR γ ρ p) = B.xiTau S (1, 1) p := by
      unfold B.xiTau C6.actR
      simp only [Equiv.apply_symm_apply]
      unfold B.lam
      rw [e1, e2]
      unfold psi at hψ
      set a := (cStd * ell k r S.z ρ).re
      set b := (cStd * ell k r S.z' (γ⁻¹ * ρ * γ)).re
      have hx : ((1 : ℝ) * (cStd * (ell k r S.z ρ + ell k r S.z (Matrix.of p.1.2))).re -
          (1 : ℝ) * (cStd * (ell k r S.z' (γ⁻¹ * ρ * γ) + ell k r S.z' (Matrix.of p.2.2))).re : ℝ) =
          (a - b) + ((1 : ℝ) * (cStd * ell k r S.z (Matrix.of p.1.2)).re -
            (1 : ℝ) * (cStd * ell k r S.z' (Matrix.of p.2.2)).re) := by
        simp only [a, b, mul_add, Complex.add_re]
        ring
      rw [hx, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_sub, mul_sub, Complex.exp_sub, hψ,
        div_self (Complex.exp_ne_zero _), one_mul]
    have hrh : B.rho S (C6.actR γ ρ p) F γ = B.rho S p F γ := by
      unfold B.rho B.sgs C6.actR
      simp only [Equiv.apply_symm_apply, hs]
    unfold D.orbIntegrand
    rw [hxi, hrh]
  have hX : Xi S w e x q = C6.actR γ (rhoX S γ w x) (Xi0 S w (Tx S γ w e x q)) := by
    apply Xi_eq <;> assumption
  obtain ⟨hρR, -⟩ : rhoX S γ w x ∈ C6.Rset γ ∧ C2.uMap k r S.z (rhoX S γ w x) = (lowS w x)ᴴ := by
    apply rhoX_spec <;> assumption
  have hρN := hρR.1
  have hρ'N := hρR.2
  have iρ : (rhoX S γ w x)⁻¹ * rhoX S γ w x = 1 := PI.PolynomialProperness.GN.inv_mul ((WeylGroupFacts.nset_iff _).1 hρN).1
  have iρ' : (γ⁻¹ * rhoX S γ w x * γ)⁻¹ * (γ⁻¹ * rhoX S γ w x * γ) = 1 :=
    PI.PolynomialProperness.GN.inv_mul ((WeylGroupFacts.nset_iff _).1 hρ'N).1
  have cρi := WeylGroupFacts.col_of_left_inv ((WeylGroupFacts.nset_iff _).1 hρN).2 iρ
  have cρi' := WeylGroupFacts.col_of_left_inv ((WeylGroupFacts.nset_iff _).1 hρ'N).2 iρ'
  have hz : C2.StdZ k r S.z := ⟨S.z_mem, S.T_pos⟩
  have hz' : C2.StdZ k r S.z' := ⟨S.z'_mem, S.T'_pos⟩
  set P := Xi0 S w (Tx S γ w e x q) with hP
  have E1 : rhoX S γ w x * Matrix.of P.1.2 =
      C2.tauM k r S.z (G.upper (e (x, q.1.2.1))) * Matrix.of q.1.2.2 := by
    have := congrArg (fun s : B.SS k r => Matrix.of s.1.2) hX
    simpa [Xi, C6.actR] using this.symm
  have E2 : (γ⁻¹ * rhoX S γ w x * γ) * Matrix.of P.2.2 =
      C2.tauM k r S.z' (G.upper q.2.2.1) * Matrix.of q.2.2.2 := by
    have := congrArg (fun s : B.SS k r => Matrix.of s.2.2) hX
    simpa [Xi, C6.actR] using this.symm
  have c1 : WeylGroupFacts.col k r (Matrix.of P.1.2) := by
    have h : Matrix.of P.1.2 = (rhoX S γ w x)⁻¹ * (rhoX S γ w x * Matrix.of P.1.2) := by
      rw [← Matrix.mul_assoc, iρ, Matrix.one_mul]
    rw [h, E1]
    exact WeylGroupFacts.col_mul cρi (WeylGroupFacts.col_mul ((WeylGroupFacts.nset_iff _).1 (A.tau_N hz (HC.upper_mem _))).2
      ((WeylGroupFacts.nset_iff _).1 hq1).2)
  have c2 : WeylGroupFacts.col k r (Matrix.of P.2.2) := by
    have h : Matrix.of P.2.2 = (γ⁻¹ * rhoX S γ w x * γ)⁻¹ * ((γ⁻¹ * rhoX S γ w x * γ) * Matrix.of P.2.2) := by
      rw [← Matrix.mul_assoc, iρ', Matrix.one_mul]
    rw [h, E2]
    exact WeylGroupFacts.col_mul cρi' (WeylGroupFacts.col_mul ((WeylGroupFacts.nset_iff _).1 (A.tau_N hz' (HC.upper_mem _))).2
      ((WeylGroupFacts.nset_iff _).1 hq2).2)
  rw [hX]
  show θ (C6.actR γ (rhoX S γ w x) P) • D.orbIntegrand S γ F (C6.actR γ (rhoX S γ w x) P) =
    θ (C6.actR γ (rhoX S γ w x) P) • D.orbIntegrand S γ F P
  rw [key hρR P c1 c2]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.OG
