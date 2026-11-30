-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.GermData.phiG_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:55:50.774747+00:00
-- url     : https://prove2.me/submissions/40c6be9a-2e6e-4c2d-a7bc-0f20746cabf0

import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_6a.hex_b6.Thm_Formalism_FourierDecayAlt_P_PBC_phi_bound
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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


section
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
section
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
private lemma norm_apply_sq_le_mul_of_psdOn {α : Type} {T : Finset α} {k : α → α → ℂ} (hk : TB.PSDOn T k) {a b : α}
    (ha : a ∈ T) (hb : b ∈ T) : ‖k a b‖ ^ 2 ≤ ‖k a a‖ * ‖k b b‖ := by

  have hs := (hk.submatrix ![(⟨a, ha⟩ : T), ⟨b, hb⟩]).det_nonneg
  rw [Matrix.det_fin_two] at hs
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at hs
  have hba : k b a = conj (k a b) := by
    have := congrFun (congrFun hk.isHermitian ⟨b, hb⟩) ⟨a, ha⟩
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hda : 0 ≤ k a a := by
    have := (hk.submatrix ![(⟨a, ha⟩ : T)]).det_nonneg
    rw [Matrix.det_fin_one] at this
    simpa using this
  have hdb : 0 ≤ k b b := by
    have := (hk.submatrix ![(⟨b, hb⟩ : T)]).det_nonneg
    rw [Matrix.det_fin_one] at this
    simpa using this
  rw [hba, Complex.mul_conj] at hs
  obtain ⟨hs1, -⟩ := Complex.le_def.mp hs
  obtain ⟨ha1, ha2⟩ := Complex.le_def.mp hda
  obtain ⟨hb1, hb2⟩ := Complex.le_def.mp hdb
  simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.mul_re, Complex.ofReal_re] at hs1 ha1 ha2 hb1 hb2
  have na : ‖k a a‖ = (k a a).re := by
    rw [← Complex.re_add_im (k a a), ← ha2]; simp [abs_of_nonneg ha1]
  have nb : ‖k b b‖ = (k b b).re := by
    rw [← Complex.re_add_im (k b b), ← hb2]; simp [abs_of_nonneg hb1]
  rw [na, nb, ← Complex.normSq_eq_norm_sq]
  rw [← ha2, ← hb2] at hs1
  linarith
private lemma entry_lemma_2 (hG : GermData Y U P Q hat) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ v, ∀ h ∈ Y, ∀ x : ℂ, x ≠ 0 → ‖U v (h, x) (h, x)‖ ≤ B ∧ ‖Q v (h, x) (h, x)‖ ≤ B)
    (v : Fin f) {h h' : H} (hh : h ∈ Y) (hh' : h' ∈ Y) {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) :
    ‖U v (h, z) (h', z')‖ ≤ B ∧ ‖P v (h, z) (h', z')‖ ≤ B ∧ ‖Q v (h, z) (h', z')‖ ≤ B := by
  have hk := hG.blk v {z, z'} (by simp [hz, hz'])
  have hp : ((h, z) : H × ℂ) ∈ Y ×ˢ ({z, z'} : Finset ℂ) := by simp [hh]
  have hq : ((h', z') : H × ℂ) ∈ Y ×ˢ ({z, z'} : Finset ℂ) := by simp [hh']
  obtain ⟨hU1, hQ1⟩ := hB v h hh z hz
  obtain ⟨hU2, hQ2⟩ := hB v h' hh' z' hz'
  have e1 : ‖U v (h, z) (h', z')‖ ^ 2 ≤ ‖U v (h, z) (h, z)‖ * ‖U v (h', z') (h', z')‖ :=
    norm_apply_sq_le_mul_of_psdOn hk (a := Sum.inl (h, z)) (b := Sum.inl (h', z')) (by simp [hp]) (by simp [hq])
  have e2 : ‖P v (h, z) (h', z')‖ ^ 2 ≤ ‖U v (h, z) (h, z)‖ * ‖Q v (h', z') (h', z')‖ :=
    norm_apply_sq_le_mul_of_psdOn hk (a := Sum.inl (h, z)) (b := Sum.inr (h', z')) (by simp [hp]) (by simp [hq])
  have e3 : ‖Q v (h, z) (h', z')‖ ^ 2 ≤ ‖Q v (h, z) (h, z)‖ * ‖Q v (h', z') (h', z')‖ :=
    norm_apply_sq_le_mul_of_psdOn hk (a := Sum.inr (h, z)) (b := Sum.inr (h', z')) (by simp [hp]) (by simp [hq])
  have m1 := mul_le_mul hU1 hU2 (norm_nonneg _) hB0
  have m2 := mul_le_mul hU1 hQ2 (norm_nonneg _) hB0
  have m3 := mul_le_mul hQ1 hQ2 (norm_nonneg _) hB0
  have n1 := norm_nonneg (U v (h, z) (h', z'))
  have n2 := norm_nonneg (P v (h, z) (h', z'))
  have n3 := norm_nonneg (Q v (h, z) (h', z'))
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)
end
end
end Formalism.FourierDecayAlt.P.PBC
end

set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
variable {Y : Finset H} {U P Q : Fin f → H × ℂ → H × ℂ → ℂ} {hat : Fin f → ℂ → H → H → ℂ}
namespace Formalism.FourierDecayAlt.P.PBC
namespace GermData
theorem _root_.solution (hG : GermData Y U P Q hat) (κ : H → H → ℂ) :
    ∃ C : ℝ, ∀ x x' : crystallineComparison.V f, ‖phiG Y κ U x x'‖ ≤ C ∧ ‖phiG Y κ P x x'‖ ≤ C ∧ ‖phiG Y κ Q x x'‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := hG.bd
  have hC : 0 ≤ (∑ h ∈ Y, ∑ h' ∈ Y, ‖κ h h'‖) * B ^ f := by positivity
  refine ⟨(∑ h ∈ Y, ∑ h' ∈ Y, ‖κ h h'‖) * B ^ f, fun x x' => ?_⟩
  unfold phiG
  by_cases hg : Good x ∧ Good x'
  · simp only [if_pos hg]
    have hE := fun v h (hh : h ∈ Y) h' (hh' : h' ∈ Y) => entry_lemma_2 hG hB0 hB v hh hh' (hg.1 v) (hg.2 v)
    exact ⟨phi_bound Y κ U B hB0 x x' fun v h hh h' hh' => (hE v h hh h' hh').1,
      phi_bound Y κ P B hB0 x x' fun v h hh h' hh' => (hE v h hh h' hh').2.1,
      phi_bound Y κ Q B hB0 x x' fun v h hh h' hh' => (hE v h hh h' hh').2.2⟩
  · simp only [if_neg hg, norm_zero]
    exact ⟨hC, hC, hC⟩
end GermData
end Formalism.FourierDecayAlt.P.PBC
