-- Prove2me | Theorems.hex_2a.hex_56.Thm_DiazModulus_finrank_ratio_mod_add_finrank_mul_mem_eq
-- name    : DiazModulus.finrank_ratio_mod_add_finrank_mul_mem_eq
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:28.382078+00:00
-- url     : https://prove2.me/theorems/2a56f0f3-4679-53c7-8c7a-f15defd5106d
-- title:
--   Theorem D, Step 3: for F ⊆ P_m, deg w = ρ and f₀ coprime to w, dim(F/f₀ mod w) + dim{z ∈ P_{m−ρ} : wz ∈ F} = dim F
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $m, \rho \ge 0$, $F \subseteq P_m$ a subspace, $w$ of degree exactly $\rho$, and $f_0$ coprime to $w$. Let $S = \{s \in A : s \bar f_0 = \bar f \text{ for some } f \in F\}$ and $K_w = \{z \in P_{m-\rho} : wz \in F\}$ (with $m - \rho = 0$ if $\rho > m$). Then $\dim S + \dim K_w = \dim F$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 3 (dim S = n − dim K_w). Rank–nullity. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 3, first bullet: `dim S + dim K_w = dim F`, `S = F/f₀ mod w`,
`K_w = {z ∈ P_{m−ρ} : wz ∈ F}`. -/
theorem finrank_ratio_mod_add_finrank_mul_mem_eq {k : Type*} [Field k] (m ρ : ℕ) (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1))
    (w f₀ : k[X]) (hw : w ≠ 0) (hρ : w.natDegree = ρ) (hf₀ : IsCoprime f₀ w)
    (S : Submodule k (AdjoinRoot w)) (hS : ∀ s : AdjoinRoot w, s ∈ S ↔ ∃ f ∈ F, AdjoinRoot.mk w f = s * AdjoinRoot.mk w f₀)
    (Kw : Submodule k k[X]) (hKw : ∀ z : k[X], z ∈ Kw ↔ z ∈ degreeLT k (m + 1 - ρ) ∧ w * z ∈ F) :
    Module.finrank k S + Module.finrank k Kw = Module.finrank k F := by
  sorry

end DiazModulus
