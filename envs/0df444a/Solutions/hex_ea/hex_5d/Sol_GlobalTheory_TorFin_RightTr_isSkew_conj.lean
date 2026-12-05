-- Prove2me | solution 1 for GlobalTheory.TorFin.RightTr.isSkew_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:04.617556+00:00
-- url     : https://prove2.me/submissions/07ee855b-97a6-4dd4-86e2-6c537e14d276

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
import Theorems.hex_a0.hex_e4.Thm_GlobalTheory_TorFin_RightTr_isSkew_conj_of
import Theorems.hex_0f.hex_7e.Thm_GlobalTheory_TorFin_RightTr_isUnit_det_of_isUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
theorem solution (hJ : IsUnit J.det) {u Z : Matrix (Fin n) (Fin n) ℂ} (hu : IsUni J u) (hZ : IsSkew J Z) :
    IsSkew J (u * Z * u⁻¹) := by
  have hd := isUnit_det_of_isUni hJ hu
  have hd' : IsUnit uᴴ.det := by rw [det_conjTranspose]; exact hd.star
  have := isSkew_conj_of (W := u * Z * u⁻¹) (Z := Z) hu
    (by rw [nonsing_inv_mul_cancel_right _ _ hd])
  unfold IsSkew at *
  rw [hZ] at this
  have h2 := congrArg (fun M => (uᴴ)⁻¹ * M * u⁻¹) this
  simp only [mul_zero, zero_mul] at h2
  rwa [mul_assoc uᴴ, nonsing_inv_mul_cancel_left _ _ hd', mul_nonsing_inv_cancel_right _ _ hd] at h2
