-- Prove2me | Theorems.hex_37.hex_9c.Thm_Auto_cdw_theorem_1_4
-- name    : Auto.cdw_theorem_1_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:58:50.129233+00:00
-- url     : https://prove2.me/theorems/379c45c1-ad01-571c-8577-141c0a2a3b09
-- title:
--   Auto: cdw theorem 1 4
-- statement:
--   **Theorem 1.4 of Cushman-Demeter-Wu.** For the canonical equal-width partition of the
--   light cone into `N` conic sectors `Γ_j` over the intervals `I_j = [(j-1)/N, j/N]`, every
--   Schwartz family with `supp(𝓕 f_j) ⊆ Γ_j` obeys the reverse square function estimate with the
--   sharp loss `C (1 + log N)^{1/4}`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2276-L2337
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L2276-L2337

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

theorem Auto.cdw_theorem_1_4 {N : ℕ} (hN : 2 ≤ N)
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ j : Fin N, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f j)) ξ)
      ⊆ capSector (1 / (N : ℝ))
          (capInterval (1 / (N : ℝ)) ((((j : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ))))) :
    nrm4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ j, f j x)
      ≤ cdwConst * (1 + Real.log N) ^ ((1:ℝ) / 4)
          * nrmS (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun j x ↦ f j x) := by sorry
