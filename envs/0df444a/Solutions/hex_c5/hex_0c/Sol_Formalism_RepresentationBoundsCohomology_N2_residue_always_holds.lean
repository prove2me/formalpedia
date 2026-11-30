-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.residue_always_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:39:44.808013+00:00
-- url     : https://prove2.me/submissions/efa0642d-9a95-4e4b-860b-7b0cb1440b96

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatResAlways := by
  unfold StatResAlways
  intro ℓ s H c r hℓ hsH hr
  have hℓR : (3:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hq0 : (0:ℝ) < (ℓ:ℝ) - 1 := by linarith
  have hne : (ℓ:ℝ) - 1 ≠ 0 := hq0.ne'
  have hsH' : (s:ℝ) ≤ H := by exact_mod_cast hsH
  have e1 : ((ℓ - 2 : ℕ) : ℝ) = (ℓ:ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ ℓ)] <;> norm_num
  have e2 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)] <;> norm_num
  have hd0 := Nat.cast_div_le (α := ℝ) (m := s + (ℓ - 2)) (n := ℓ - 1)
  rw [Nat.cast_add, e1, e2] at hd0
  have hA : (H:ℝ) / ((ℓ:ℝ) - 1) + 1 - ((s:ℝ) + ((ℓ:ℝ) - 2)) / ((ℓ:ℝ) - 1) =
      ((H:ℝ) - s + 1) / ((ℓ:ℝ) - 1) := by
    field_simp
    ring
  have hA0 : 0 ≤ ((H:ℝ) - s + 1) / ((ℓ:ℝ) - 1) := div_nonneg (by linarith) hq0.le
  have hB : (H:ℝ) * (2 * (ℓ:ℝ) - 1) / ((ℓ:ℝ) - 1) ^ 2 + 1 -
      (((s:ℝ) + ((ℓ:ℝ) - 2)) / ((ℓ:ℝ) - 1) + (s:ℝ) * (ℓ:ℝ) / ((ℓ:ℝ) - 1) ^ 2) =
      (((H:ℝ) - s) * (2 * (ℓ:ℝ) - 1) + ((ℓ:ℝ) - 1)) / ((ℓ:ℝ) - 1) ^ 2 := by
    field_simp
    ring
  have hB0 : 0 ≤ (((H:ℝ) - s) * (2 * (ℓ:ℝ) - 1) + ((ℓ:ℝ) - 1)) / ((ℓ:ℝ) - 1) ^ 2 := by
    apply div_nonneg ?_ (sq_nonneg _)
    have h5 : (0:ℝ) ≤ (H:ℝ) - s := by linarith
    have h6 : (0:ℝ) ≤ 2 * (ℓ:ℝ) - 1 := by linarith
    nlinarith [mul_nonneg h5 h6]
  constructor
  · linarith
  · linarith
end Formalism.RepresentationBoundsCohomology.N2
