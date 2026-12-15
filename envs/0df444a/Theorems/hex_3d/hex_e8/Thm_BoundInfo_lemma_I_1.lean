-- Prove2me | Theorems.hex_3d.hex_e8.Thm_BoundInfo_lemma_I_1
-- name    : BoundInfo.lemma_I_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:10.608784+00:00
-- url     : https://prove2.me/theorems/3de89de7-7862-5267-80a2-ea98f72d8b33
-- title:
--   Lemma I.1: the GGK criterion for coset filters
-- statement:
--   For every $n$, every subspace $L\le\mathbb F_3^n$, every $e\notin L$, $C=L+e$, the sets $A_1=L$, $A_2=B_1=C$, $B_2=L+2e=-C$ (I.23), and every $2\le\alpha\le5$: the strict GGK inequality on $n$ copies of the Table II source holds iff $\sum_{d\in G(C)}W(d)>\sqrt{\big(\sum_{d\in-C}W(d)\big)\big(\sum_{d\in L}W(d)\big)}$ (I.25).
--
--   Differences from the source:
--   - encoding: the cosets L, L + e, L + 2e and −C of a subspace L ≤ F₃ⁿ → finite sets coset L e = {x : x − e ∈ L}, and −C as the image of coset L e under negation; reason: the same sets
--   - encoding: X, Y ∈ F₃, Eve's symbol ⊥ on the diagonal and (x, y) off it → ZMod 3 and Option (ZMod 3 × ZMod 3) with none = ⊥ (the diagonal symbols some (x, x) have probability zero); reason: relabelling; zero-probability symbols change no quantity
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Lemma I.1, p. 18

import Mathlib
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

namespace BoundInfo

/-- Lemma I.1 (GGK criterion for coset filters), arXiv:2607.25838v2, p. 18: for a subspace
`L ≤ F₃ⁿ`, `e ∉ L`, `C = L + e` and the sets `A₁ = L`, `A₂ = B₁ = C`, `B₂ = L + 2e = −C` of
(I.23), the strict GGK inequality for `n` copies of the source (I.1) is equivalent to
`∑_{d ∈ G(C)} W(d) > √((∑_{d ∈ −C} W(d)) (∑_{d ∈ L} W(d)))` (I.25). -/
theorem lemma_I_1 (n : ℕ) (L : Submodule (ZMod 3) (Fin n → ZMod 3)) (e : Fin n → ZMod 3)
    (he : e ∉ L) (α : ℝ) (h₂ : 2 ≤ α) (h₅ : α ≤ 5) :
    GGKInequality (horSource α) n (coset L 0) (coset L e) (coset L e) (coset L (2 • e)) ↔
      Real.sqrt ((∑ d ∈ (coset L e).image (fun d => -d), wordWeight α d) *
          (∑ d ∈ coset L 0, wordWeight α d)) <
        ∑ d ∈ goodSet (coset L e), wordWeight α d := by sorry

end BoundInfo
