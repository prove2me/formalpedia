-- Prove2me | Theorems.hex_43.hex_a3.Thm_Auto_corollary_2_3_capFamily
-- name    : Auto.corollary_2_3_capFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:45:38.612223+00:00
-- url     : https://prove2.me/theorems/43a30f1a-707a-509a-9a20-965d8d6381c3
-- title:
--   Auto: corollary 2 3 cap Family
-- statement:
--   **Lemma 4.2's input**: an equal-cap family satisfies both hypotheses of Corollary 2.3,
--   so `‖V‖₂² ≤ 4 ‖S‖₄⁴` with no logarithmic loss.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L715-L746
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L715-L746

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap

theorem Auto.corollary_2_3_capFamily {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hmono : ∀ m n : Fin M, m < n → 11 * w ≤ c n - c m)
    (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f n)) ξ)
      ⊆ capSector w (capInterval w (c n))) :
    ∫ x, bigV (fun n x ↦ f n x) x ^ 2 ∂(MeasureTheory.volume :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
      ≤ 4 * pow4S MeasureTheory.volume (fun n x ↦ f n x) := by sorry
