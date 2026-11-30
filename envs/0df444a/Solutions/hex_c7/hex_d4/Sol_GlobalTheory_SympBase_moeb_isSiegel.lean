-- Prove2me | solution 1 for GlobalTheory.SympBase.moeb_isSiegel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:37:35.254131+00:00
-- url     : https://prove2.me/submissions/ade3f97f-4da1-4b1d-a772-b0eea48261ee

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Theorems.hex_45.hex_d8.Thm_GlobalTheory_SympBase_moeb_eq
import Theorems.hex_b0.hex_5e.Thm_GlobalTheory_SympBase_hecke_relation_image
import Theorems.hex_09.hex_81.Thm_GlobalTheory_SympBase_rel_H
import Theorems.hex_2a.hex_1b.Thm_GlobalTheory_SympBase_isUnit_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
open ComplexOrder
namespace GlobalTheory.SympBase
theorem _root_.solution (γ : Sp g) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsSiegel τ) :
    IsSiegel (moeb γ τ) := by
  have hu := isUnit_den γ hτ
  have hd := (isUnit_iff_isUnit_det _).1 hu
  have h1 : den γ τ * (den γ τ)⁻¹ = 1 := mul_nonsing_inv _ hd
  have hT := hecke_relation_image γ τ
  have hH := rel_H γ τ
  rw [moeb_eq]
  set P := numer γ τ
  set Q := den γ τ
  set R := Q⁻¹
  have hs : (P * R).IsSymm := by
    rw [hτ.1.eq, sub_self] at hT
    have h2 : Rᵀ * (Qᵀ * P - Pᵀ * Q) * R = P * R - (P * R)ᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← transpose_mul, h1, transpose_one,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, transpose_mul]
    rw [hT, Matrix.mul_zero, Matrix.zero_mul] at h2
    exact (sub_eq_zero.1 h2.symm).symm
  refine ⟨hs, (GlobalTheory.IndefiniteRowSideFullHecke.PluriharmonicHolomorphic.posDef_im_iff hs).2 ?_⟩
  have h2 : Rᴴ * (Qᴴ * P - Pᴴ * Q) * R = P * R - (P * R)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← conjTranspose_mul, h1,
      conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one,
      conjTranspose_mul]
  have hp := ((GlobalTheory.IndefiniteRowSideFullHecke.PluriharmonicHolomorphic.posDef_im_iff hτ.1).1 hτ.2).conjTranspose_mul_mul_same (B := R)
    (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 hu))
  rwa [Matrix.mul_smul, Matrix.smul_mul, ← hH, h2] at hp
end GlobalTheory.SympBase
