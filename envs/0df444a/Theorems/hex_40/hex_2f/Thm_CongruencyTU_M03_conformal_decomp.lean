-- Prove2me | Theorems.hex_40.hex_2f.Thm_CongruencyTU_M03_conformal_decomp
-- name    : CongruencyTU.M03.conformal_decomp
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-12-14T02:35:41.780163+00:00
-- url     : https://prove2.me/theorems/402ff86c-04ae-5e17-a3fa-9f6a46f0eb92
-- title:
--   Conformal elementary decomposition for totally unimodular matrices
-- statement:
--   For any totally unimodular integer matrix T and any two integer vectors x₀ and y, y − x₀ is a nonnegative integer combination of at most n elementary vectors of T that are sign-conformal with both T(y − x₀) and y − x₀.
-- source:
--   Auxiliary result for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The implementation and its verification are original to this formalization.

import Mathlib
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_c0.hex_a5.Def_CongruencyTU_Appendable

open Matrix CongruencyTU

theorem CongruencyTU.M03.conformal_decomp {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ)
    (x₀ y : Fin n → ℤ) (hT : T.IsTotallyUnimodular) :
    ∃ (ys : Fin n → Fin n → ℤ) (lam : Fin n → ℕ),
      y - x₀ = ∑ i, (lam i : ℤ) • ys i ∧
      (∀ i, IsElementary T (ys i)) ∧
      (∀ i r, (0 ≤ (T *ᵥ (y - x₀)) r → 0 ≤ (T *ᵥ ys i) r) ∧
              ((T *ᵥ (y - x₀)) r ≤ 0 → (T *ᵥ ys i) r ≤ 0)) ∧
      (∀ i j, (0 ≤ (y - x₀) j → 0 ≤ ys i j) ∧
              ((y - x₀) j ≤ 0 → ys i j ≤ 0)) := by sorry
