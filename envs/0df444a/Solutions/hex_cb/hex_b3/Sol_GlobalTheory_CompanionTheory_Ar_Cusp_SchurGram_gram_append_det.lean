-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram.gram_append_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:07.981126+00:00
-- url     : https://prove2.me/submissions/9ababc6c-0f9a-41bb-96ea-ab1e2e08806d

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_1b.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrame
import Theorems.hex_d7.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_sub_right
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_smul_right
import Theorems.hex_a5.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_sub_left
import Theorems.hex_4d.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_smul_left
import Theorems.hex_78.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_sum_right
import Theorems.hex_ce.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_sum_left
import Theorems.hex_a7.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_gram_det_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left
import Theorems.hex_7e.hex_2e.Thm_LevelTowerAlt_ip_sum_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.Regular
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
theorem _root_.solution {r k : ℕ} (w : Fin r → Fin g → ℂ) (x : Fin k → Fin g → ℂ) (hw : LinearIndependent ℂ w) :
    ∃ M : Matrix (Fin r) (Fin k) ℂ,
      (∀ b j, R.ip (w b) (x j - ∑ a, M a j • w a) = 0) ∧
      (R.gram (Fin.append w x)).det =
        (R.gram w).det * (R.gram fun j => x j - ∑ a, M a j • w a).det := by
  classical
  have hdet : IsUnit (R.gram w).det := isUnit_iff_ne_zero.2 (gram_det_ne_zero R w hw)
  set A := R.gram w with hA
  let _ := Matrix.invertibleOfIsUnitDet A hdet
  let Bm : Matrix (Fin r) (Fin k) ℂ := Matrix.of fun a j => R.ip (w a) (x j)
  let C : Matrix (Fin k) (Fin r) ℂ := Matrix.of fun i b => R.ip (x i) (w b)
  let D := R.gram x
  let M := A⁻¹ * Bm
  have hAM : A * M = Bm := Matrix.mul_nonsing_inv_cancel_left _ _ hdet
  have horth : ∀ b j, R.ip (w b) (x j - ∑ a, M a j • w a) = 0 := by
    intro b j
    have e := congrFun (congrFun hAM b) j
    rw [Matrix.mul_apply] at e
    have h2 : ∑ a, M a j * R.ip (w b) (w a) = R.ip (w b) (x j) := by
      simpa [mul_comm, A, RiemLat.gram, Bm] using e
    rw [ip_sub_right, ip_sum_right]
    simp only [ip_smul_right]
    rw [h2, sub_self]
  refine ⟨M, horth, ?_⟩
  have hblock : (R.gram (Fin.append w x)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A Bm C D := by
    ext (a | a) (b | b) <;> simp [RiemLat.gram, Bm, C, D, A]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hblock, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv]
  congr 2
  ext i j
  have e1 : (D - C * A⁻¹ * Bm) i j = R.ip (x i) (x j) - ∑ a, M a j * R.ip (x i) (w a) := by
    rw [Matrix.mul_assoc, Matrix.sub_apply, Matrix.mul_apply]
    simp [D, C, RiemLat.gram, M, mul_comm]
  have e2 : R.ip (x i - ∑ a, M a i • w a) (x j - ∑ a, M a j • w a) =
      R.ip (x i) (x j) - ∑ a, M a j * R.ip (x i) (w a) := by
    rw [ip_sub_left, ip_sum_left]
    simp only [ip_smul_left, horth, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [ip_sub_right, ip_sum_right]
    simp only [ip_smul_right]
  rw [e1]
  exact e2.symm
end GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
