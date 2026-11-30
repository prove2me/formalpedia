-- Prove2me | Theorems.hex_41.hex_af.Thm_Auto_pow4_sum_le_of_capPartition
-- name    : Auto.pow4_sum_le_of_capPartition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:57:12.415288+00:00
-- url     : https://prove2.me/theorems/41afc387-b548-56e3-9574-3da496d2e0f9
-- title:
--   Auto: pow4 sum le of cap Partition
-- statement:
--   **Theorem 1.4, dyadic form.** For the equal-width partition of `[0,1]` into `N`
--   intervals and the corresponding caps on the cone, the fourth power of the `L⁴` norm of
--   `∑ f_j` is at most `1331 (1 + 4 ‖𝓕⁻ψ‖_{L¹} √(7L))²` times `‖S‖₄⁴`, where `L = n + 1` and
--   `N ≤ 2ⁿ`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2041-L2244
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2041-L2244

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
open scoped Pointwise SchwartzMap ComplexConjugate

theorem Auto.pow4_sum_le_of_capPartition {N : ℕ} (hN : 2 ≤ N)
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ j : Fin N, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f j)) ξ)
      ⊆ capSector (1 / (N : ℝ))
          (capInterval (1 / (N : ℝ)) ((((j : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)))))
    {n : ℕ} (hNn : (N : ℝ) ≤ 2 ^ n) :
    pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ j, f j x)
      ≤ 1331 * (1 + 4 * psiL1 * Real.sqrt (7 * ((n : ℝ) + 1))) ^ 2
          * pow4S (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun j x ↦ f j x) := by sorry
