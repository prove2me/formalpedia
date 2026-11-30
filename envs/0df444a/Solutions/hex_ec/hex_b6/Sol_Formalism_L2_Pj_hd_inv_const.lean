-- Prove2me | solution 1 for Formalism.L2.Pj.hd_inv_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:37:17.885394+00:00
-- url     : https://prove2.me/submissions/68d12657-e296-4ddf-8ba6-3d13e82edb9d

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {Λ : Type*} [CommRing Λ] {σ : Type*} [DecidableEq σ] (hd : (σ →₀ ℕ) → Λ →+ Λ)
variable {hd}
namespace Formalism.L2.Pj
theorem _root_.solution (hd0 : ∀ x, hd 0 x = x)
    (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) {u : Λ} (hu : IsUnit u)
    (hc : ∀ β, β ≠ 0 → hd β u = 0) (β : σ →₀ ℕ) (hβ : β ≠ 0) : hd β (↑hu.unit⁻¹ : Λ) = 0 := by
  have h := hdm β u ↑hu.unit⁻¹
  rw [hu.mul_val_inv, hd_one' hd0 hdm β hβ] at h
  have h0 : ((0 : σ →₀ ℕ), β) ∈ antidiagonal β := mem_antidiagonal.2 (zero_add β)
  rw [← add_sum_erase _ _ h0, hd0] at h
  have hr : ∑ q ∈ (antidiagonal β).erase (0, β), hd q.1 u * hd q.2 ↑hu.unit⁻¹ = 0 := by
    refine sum_eq_zero fun q hq => ?_
    have hq1 := mem_erase.1 hq
    have h12 : q.1 + q.2 = β := mem_antidiagonal.1 hq1.2
    have hne : q.1 ≠ 0 := fun h => hq1.1 (Prod.ext h (by rw [← h12, h, zero_add]))
    rw [hc _ hne, zero_mul]
  rw [hr, add_zero] at h
  calc hd β (↑hu.unit⁻¹ : Λ) = ↑hu.unit⁻¹ * (u * hd β ↑hu.unit⁻¹) := by
        rw [← mul_assoc, hu.val_inv_mul, one_mul]
    _ = 0 := by rw [← h, mul_zero]
end Formalism.L2.Pj
