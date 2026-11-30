-- Prove2me | solution 1 for kyFan_le_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:12:13.76086+00:00
-- url     : https://prove2.me/submissions/9828f0a2-279a-407b-a525-d6c9a1ac8d97

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution (m : ℕ) (A : E →L[ℂ] E) : kyFan m A ≤ ENNReal.ofReal (m * ‖A‖) := by
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun v => iSup_le fun hv => ?_
  unfold diagSum
  calc ∑ i, ENNReal.ofReal (RCLike.re ⟪v i, A (v i)⟫_ℂ) ≤ ∑ _i : Fin n, ENNReal.ofReal ‖A‖ := by
        refine Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_
        calc RCLike.re ⟪v i, A (v i)⟫_ℂ ≤ ‖⟪v i, A (v i)⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖v i‖ * ‖A (v i)‖ := norm_inner_le_norm _ _
          _ ≤ ‖v i‖ * (‖A‖ * ‖v i‖) := by gcongr; exact A.le_opNorm _
          _ = ‖A‖ := by rw [hv.1 i]; ring
    _ = ENNReal.ofReal (n * ‖A‖) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (m * ‖A‖) := by
        apply ENNReal.ofReal_le_ofReal
        gcongr
