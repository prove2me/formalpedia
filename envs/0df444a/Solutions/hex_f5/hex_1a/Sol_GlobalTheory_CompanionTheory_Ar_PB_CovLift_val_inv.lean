-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovLift.val_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:12:21.703508+00:00
-- url     : https://prove2.me/submissions/97a71643-8e2e-4653-bcbe-8249e47b5fe6

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Theorems.hex_45.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovLift_isValueAt_sum
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_6c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_exists_isValueAt
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_54.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_one_841979791225
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovLift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
namespace GlobalTheory.CompanionTheory.Ar.PB.CovLift
theorem _root_.solution (M : FlagModel y Ψ N j) (M' : FlagModel y' Ψ N j) (Cv : FlagCover M' M)
    {t : (Σ k, baseIdx ι' M'.blk k) → ℂ} (ht : t ∈ mcPts (mCoordIdeal M'.x)) (F' : FrameData ι' Ψ N M'.Ω M'.blk)
    (F : FrameData ι Ψ N M.Ω M.blk) (hF' : M'.IsFrame F') (hF : M.IsFrame F) (hg' : M'.GoodAt F' (mCoordIdeal t))
    (hg : M.GoodAt F (mCoordIdeal (t ∘ Cv.v))) (τ : Ψ) :
    (Matrix.of fun a b => valAt M'.x (((F'.T τ)⁻¹ * (F.T τ).map Cv.φ) a b) t) * Cv.trans F' F t τ = 1 := by
  have hd' : IsUnit (F'.T τ).det := ((hF'.1 τ).2).isUnit
  have hd : IsUnit ((F.T τ).map Cv.φ).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((map_ne_zero Cv.φ).2 (hF.1 τ).2).isUnit
  have hAB : ((F'.T τ)⁻¹ * (F.T τ).map Cv.φ) * (((F.T τ).map Cv.φ)⁻¹ * F'.T τ) = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd, Matrix.nonsing_inv_mul _ hd']
  have hA : ∀ a b, ∃ v, IsValueAt M'.x (((F'.T τ)⁻¹ * (F.T τ).map Cv.φ) a b) t v := fun a b =>
    ValRing.exists_isValueAt ht (Cv.agree t ht F' F hF' hF hg' hg τ a b).2
  have hB : ∀ a b, ∃ v, IsValueAt M'.x ((((F.T τ).map Cv.φ)⁻¹ * F'.T τ) a b) t v := fun a b =>
    ValRing.exists_isValueAt ht (Cv.agree t ht F' F hF' hF hg' hg τ a b).1
  choose vA hvA using hA
  choose vB hvB using hB
  ext a b
  have hv := isValueAt_sum (x := M'.x) (t := t) Finset.univ
    (fun c => ((F'.T τ)⁻¹ * (F.T τ).map Cv.φ) a c * (((F.T τ).map Cv.φ)⁻¹ * F'.T τ) c b)
    (fun c => vA a c * vB c b) fun c => isValueAt_mul (hvA a c) (hvB c b)
  rw [← Matrix.mul_apply, hAB, Matrix.one_apply] at hv
  have e : ((Matrix.of fun a b => valAt M'.x (((F'.T τ)⁻¹ * (F.T τ).map Cv.φ) a b) t) * Cv.trans F' F t τ) a b =
      ∑ c, vA a c * vB c b := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by
      simp only [Matrix.of_apply, FlagCover.trans]
      rw [valAt_eq ht (hvA a c), valAt_eq ht (hvB c b)]
  rw [e, Matrix.one_apply]
  split_ifs with hab
  · rw [if_pos hab] at hv
    exact isValueAt_one ht hv
  · rw [if_neg hab] at hv
    exact isValueAt_zero ht hv
end GlobalTheory.CompanionTheory.Ar.PB.CovLift
