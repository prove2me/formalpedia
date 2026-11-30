-- Prove2me | solution 1 for GlobalTheory.ThAdd.isDl_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:13:47.708467+00:00
-- url     : https://prove2.me/submissions/755f3d95-cd14-4b73-b33e-f1af8ba9a648

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Theorems.hex_d7.hex_e0.Thm_GlobalTheory_ThAdd_theta_mul
import Theorems.hex_93.hex_3a.Thm_GlobalTheory_ThAdd_Ig_mul
import Theorems.hex_b1.hex_03.Thm_GlobalTheory_ThAdd_Dv_add
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_ThAdd_Dv_mul
import Theorems.hex_b2.hex_fa.Thm_GlobalTheory_ThAdd_dv_iff
import Theorems.hex_28.hex_0d.Thm_GlobalTheory_ThAdd_prim_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThAdd
open GlobalTheory.KZ GlobalTheory.Glue
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.ThAdd
theorem _root_.solution {X : Tower Ω ε} {A : ValuationSubring Ω} {l n : ℕ} {s : ℚ} {f f' : X.K} {φ φ' : HahnSeries ℚ Ω}
    (h : IsDl X A l n s f φ) (h' : IsDl X A l n s f' φ') : IsDl X A l n s (f * f') (φ + φ') := by
  obtain ⟨hφ, a, b, κ, hκ, e, pa, pb, c⟩ := h
  obtain ⟨hφ', a', b', κ', hκ', e', pa', pb', c'⟩ := h'
  refine ⟨fun r => by rw [HahnSeries.coeff_add]; exact add_mem (hφ r) (hφ' r),
    a * a', b * b', κ * κ', mul_ne_zero hκ hκ', ?_, ?_, ?_, ?_⟩
  · calc f * f' * (b * b') = (f * b) * (f' * b') := by ring
      _ = _ := by rw [e, e', map_mul]; ring
  · rw [map_mul]; exact prim_mul pa pa'
  · rw [map_mul]; exact prim_mul pb pb'
  · rw [dv_iff] at c c' ⊢
    rw [map_mul, map_mul, theta_mul, theta_mul]
    have key : (φ + φ') * (X.exp a * X.exp a') * (X.exp b * X.exp b') -
        ((theta s (X.exp a) * X.exp a' + X.exp a * theta s (X.exp a')) * (X.exp b * X.exp b') -
          X.exp a * X.exp a' * (theta s (X.exp b) * X.exp b' + X.exp b * theta s (X.exp b'))) =
        (φ * X.exp a * X.exp b - (theta s (X.exp a) * X.exp b - X.exp a * theta s (X.exp b))) * (X.exp a' * X.exp b') +
        (φ' * X.exp a' * X.exp b' - (theta s (X.exp a') * X.exp b' - X.exp a' * theta s (X.exp b'))) * (X.exp a * X.exp b) := by
      ring
    rw [key]
    exact (c.mul (Ig.mul pa'.1 pb'.1)).add (c'.mul (Ig.mul pa.1 pb.1))
end GlobalTheory.ThAdd
