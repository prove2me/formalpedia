-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx3.geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:44.772595+00:00
-- url     : https://prove2.me/submissions/efd3b3a2-6f75-4012-9d66-a2b745aa0e74

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Definitions.hex_36.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PolynomialMapProper
import Definitions.hex_d7.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SectionDecomposition
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b1.hex_9f.Thm_Formalism_FourierDecayAlt_P_B6_gN_mul_le
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_73.hex_73.Thm_Formalism_FourierDecayAlt_P_C2x7_N_sub_S
import Theorems.hex_46.hex_62.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_closedR
import Theorems.hex_82.hex_ee.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_N_sub_S
import Theorems.hex_1d.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rset_eq
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_f1.hex_b6.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_gN_mul_le
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_3d.hex_46.Thm_Formalism_FourierDecayAlt_P_c2_section_decomp
import Theorems.hex_eb.hex_1c.Thm_Formalism_FourierDecayAlt_P_norm_of_inverse
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_6f.hex_c5.Thm_PI_PolynomialProperness_GN_gN_mul_le
import Theorems.hex_e0.hex_4e.Thm_PI_PolynomialProperness_GN_gN_nonneg
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx3
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Dx3
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) {γ : B.Mat k r} (hγ : γ ∈ B.GV k r) (hpos : 0 < Gf k r D.z D.z' γ)
    {e : ℕ} {CP : ℝ}
    (hCP : ∀ σ ∈ C2.Sg k r D.z D.z' γ, ∀ s' ∈ Sset k r D.z', B.gN σ + B.gN s' ≤ CP * B.gN (σ⁻¹ * γ * s') ^ e)
    (hmono : C2.IsMonomial (Zhat k r D.z D.z' γ))
    {n n' : B.Mat k r} (hn : n ∈ Nset k r) (hn' : n' ∈ Nset k r) :
    ∃ ρ σ : B.Mat k r, ∃ X : ℝ, ρ ∈ C6.Rset γ ∧ σ ∈ B.GV k r ∧ n = ρ * σ ∧ B.gN σ ≤ X ∧
      X ≤ CP * B.gN (n⁻¹ * γ * n') ^ e ∧ B.gN n' ≤ (B.gN γ⁻¹ * B.gN γ) * B.gN n * X ^ 2 := by
  obtain ⟨⟨ρ, σ⟩, ⟨hρ, hσSg, hnρσ⟩, -⟩ := P.c2_section_decomp k r D.z D.z' γ (P.Dx2.Rad.std D) ⟨hγ, hpos⟩ hmono n
    (P.Dx2.Rad.N_sub_S D.z hn)
  simp only at hρ hσSg hnρσ
  rw [← P.Dx2.Rad.rset_eq D hγ hpos] at hρ
  have hγu : IsUnit γ.det := (P.unitary_group_closed k r).unit γ hγ
  have hRg := P.Dx2.OrbJ.closedR hγu
  have hNg := P.unipotent_radical_closed k r
  have hρu : IsUnit ρ.det := hRg.unit ρ hρ
  have hρi : ρ⁻¹ ∈ C6.Rset γ := hRg.inv_mem ρ hρ
  have hσe : σ = ρ⁻¹ * n := by rw [hnρσ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hρu, Matrix.one_mul]
  have hσN : σ ∈ Nset k r := by rw [hσe]; exact hNg.mul_mem _ hρi.1 _ hn
  have hσG : σ ∈ B.GV k r := hσN.1
  set s'' := γ⁻¹ * ρ⁻¹ * γ * n' with hs''
  have hs''N : s'' ∈ Nset k r := hNg.mul_mem _ hρi.2 _ hn'
  have hσu : IsUnit σ.det := hNg.unit σ hσN
  have hkey : σ⁻¹ * γ * s'' = n⁻¹ * γ * n' := by
    rw [hσe, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hρu, hs'']
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hγu, Matrix.mul_nonsing_inv_cancel_left _ _ hρu]
  refine ⟨ρ, σ, B.gN σ + B.gN s'', hρ, hσG, hnρσ, ?_, ?_, ?_⟩
  · linarith [P.B6.gN_nonneg s'']
  · have := hCP σ hσSg s'' (P.Dx2.Rad.N_sub_S D.z' hs''N)
    rwa [hkey] at this
  · have hn'e : n' = γ⁻¹ * ρ * γ * s'' := by
      rw [hs'']
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ hγu, Matrix.mul_nonsing_inv_cancel_left _ _ hρu,
        Matrix.nonsing_inv_mul_cancel_left _ _ hγu]
    have hρe : ρ = n * σ⁻¹ := by rw [hnρσ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hσu, Matrix.mul_one]
    have hgρ : B.gN ρ ≤ B.gN n * B.gN σ := by
      rw [hρe]
      calc B.gN (n * σ⁻¹) ≤ B.gN n * B.gN σ⁻¹ := P.B6.gN_mul_le _ _
        _ = B.gN n * B.gN σ := by rw [(P.norm_of_inverse k r σ hσG).1]
    have h0 := P.B6.gN_nonneg (γ⁻¹ : B.Mat k r)
    have h0' := P.B6.gN_nonneg γ
    have h0n := P.B6.gN_nonneg n
    have h0s := P.B6.gN_nonneg σ
    have h0s'' := P.B6.gN_nonneg s''
    have h0ρ := P.B6.gN_nonneg ρ
    calc B.gN n' = B.gN (γ⁻¹ * ρ * γ * s'') := by rw [← hn'e]
      _ ≤ B.gN γ⁻¹ * B.gN ρ * B.gN γ * B.gN s'' := by
        refine (P.B6.gN_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ h0s'')
        refine (P.B6.gN_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ h0')
        exact P.B6.gN_mul_le _ _
      _ ≤ B.gN γ⁻¹ * (B.gN n * B.gN σ) * B.gN γ * B.gN s'' := by
        have := mul_le_mul_of_nonneg_left hgρ h0
        have := mul_le_mul_of_nonneg_right this h0'
        exact mul_le_mul_of_nonneg_right this h0s''
      _ ≤ (B.gN γ⁻¹ * B.gN γ) * B.gN n * (B.gN σ + B.gN s'') ^ 2 := by
        have hX : B.gN σ * B.gN s'' ≤ (B.gN σ + B.gN s'') ^ 2 := by nlinarith
        have hc : 0 ≤ B.gN γ⁻¹ * B.gN γ * B.gN n := by positivity
        calc B.gN γ⁻¹ * (B.gN n * B.gN σ) * B.gN γ * B.gN s''
            = (B.gN γ⁻¹ * B.gN γ * B.gN n) * (B.gN σ * B.gN s'') := by ring
          _ ≤ (B.gN γ⁻¹ * B.gN γ * B.gN n) * (B.gN σ + B.gN s'') ^ 2 := mul_le_mul_of_nonneg_left hX hc
end Formalism.FourierDecayAlt.P.Dx3
