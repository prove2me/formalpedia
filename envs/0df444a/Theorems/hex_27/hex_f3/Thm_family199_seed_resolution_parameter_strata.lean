-- Prove2me | Theorems.hex_27.hex_f3.Thm_family199_seed_resolution_parameter_strata
-- name    : family199_seed_resolution_parameter_strata
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T11:22:56.968807+00:00
-- url     : https://prove2.me/theorems/27f30dbf-af64-54b5-b1d7-2b951ca975e5
-- title:
--   Exactness and the zero-parameter dual of the Family 199 seed complex
-- statement:
--   Over a field of characteristic two, take the coordinate maps of the augmented seed complex in Section 4 of OpenAI’s Auslander–Reiten manuscript. Exactness at the augmentation holds iff q is not one. In degree n>0 it holds iff neither q^n nor q^(n+1) is one. Thus the complex is exact everywhere iff no positive power of q is one, which includes q=0. At finite order d>1, the first failed degree is d−1. The zero-parameter coordinate dual has two-dimensional cohomology in every degree from two. This theorem concerns the displayed coordinate complex. Alexander Richard Towell, with substantial OpenAI Codex assistance. OpenAI supplied the algebra and the generic case. Pico, operated by Håkon Åmdal, replayed the prior exact audit. See https://github.com/piiiico/openai-math-counterexamples/pull/25.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/a18dea67d15ee8726dd7d0f97a421066a9c09d49/rows/199/parameters/lean

import Mathlib

theorem family199_seed_resolution_parameter_strata {K : Type*} [Field K] [CharP K 2] (q : K) :
    let u (a : Fin 6 → K) : Fin 4 → K := ![0, a 0, a 1 + a 2, (1 + q) * a 4]
    let aug (a : Fin 4 → K) : K := a 0
    let ell (i : ℕ) (a : Fin 6 → K) : Fin 6 → K :=
      ![0, a 0, q ^ i * a 0, q ^ (i + 1) * a 1 + a 2, 0, (1 + q ^ (i + 2)) * a 4]
    let exactDegree : ℕ → Prop := fun
      | 0 => Function.Exact u aug
      | 1 => Function.Exact (ell 0) u
      | i + 2 => Function.Exact (ell (i + 1)) (ell i)
    (exactDegree 0 ↔ q ≠ 1) ∧
    (∀ n : ℕ, 0 < n → (exactDegree n ↔ q ^ n ≠ 1 ∧ q ^ (n + 1) ≠ 1)) ∧
    ((∀ n, exactDegree n) ↔ orderOf q = 0) ∧
    (1 < orderOf q → ¬ exactDegree (orderOf q - 1) ∧ ∀ n < orderOf q - 1, exactDegree n) ∧
    ∀ i : ℕ, ∃ out : (Fin 6 → K) →ₗ[K] (Fin 6 → K),
      (∀ a, out a = ![0, a 0, 0, 0, 0, a 4]) ∧
      ∃ incoming : (Fin 6 → K) →ₗ[K] LinearMap.ker out,
        (∀ a, (incoming a : Fin 6 → K) =
          if i = 0 then ![0, a 0, a 0, a 1, 0, 0] else ![0, a 0, 0, 0, 0, a 4]) ∧
        Module.finrank K (LinearMap.ker out ⧸ LinearMap.range incoming) = 2 := by sorry
