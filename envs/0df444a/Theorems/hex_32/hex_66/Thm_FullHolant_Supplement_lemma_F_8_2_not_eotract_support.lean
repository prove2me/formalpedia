-- Prove2me | Theorems.hex_32.hex_66.Thm_FullHolant_Supplement_lemma_F_8_2_not_eotract_support
-- name    : FullHolant.Supplement.lemma_F_8_2_not_eotract_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:13:00.022138+00:00
-- url     : https://prove2.me/theorems/32668003-6f1a-5735-a0e9-b4266e7686d3
-- title:
--   Lemma F.8.2 — the six-string EO support violates the support clause of EOTract for both signs $\varepsilon = \pm1$
-- statement:
--   Let $S = \mathrm{HW}^{=}_4$ be the six weight-two strings of length four, which is the support of the quaternary $h$ in (F.32). The support clause of Definition F.3.3 with sign $\varepsilon$ requires, for all $\alpha, \beta, \gamma \in S$ with $\delta = \alpha \oplus \beta \oplus \gamma$, that $\delta \in S$ or $\varepsilon\, q_4(\delta) > 0$, where $q_4(\delta) = 2\,\mathrm{wt}(\delta) - 4$.
--
--   For each sign $\varepsilon \in \{+1, -1\}$ this clause fails:
--
--   1. For $\varepsilon = +1$, take $\alpha = 1100$, $\beta = 1010$, $\gamma = 0110$. Then $\delta = 0000 \notin S$ and $q_4(\delta) = -4$, so $\varepsilon q_4(\delta) \le 0$.
--   2. For $\varepsilon = -1$, take $\alpha = 0011$, $\beta = 0101$, $\gamma = 1001$. Then $\delta = 1111 \notin S$ and $q_4(\delta) = 4$, so $\varepsilon q_4(\delta) \le 0$.
--
--   Hence no shared sign satisfies the support clause, so $\neg\mathrm{EOTract}(\{h\})$. Theorem F.4.1 then makes $K$-$\mathrm{Holant}(\{h\})$ #P-hard, which completes the matching-product case of Lemma F.8.2.
--
--   **Formalization Note.** Strings are `Fin 4 → Bool` with entries in the order of the displayed bit strings, and membership in $S$ is weight $2$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.8.2 ('its supported triples include 1100 ⊕ 1010 ⊕ 0110 = 0000, 0011 ⊕ 0101 ⊕ 1001 = 1111 ... The first identity rules out the positive sign and the second rules out the negative sign in the support clause of EOTract. Hence ¬EOTract({h})'), pp.F-56–F-57 (PDF pp.74–75); support clause from Definition F.3.3(1), p.F-13.

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card

open Finset

namespace FullHolant.Supplement

theorem lemma_F_8_2_not_eotract_support :
    ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      ∃ α β γ : Fin 4 → Bool,
        (univ.filter fun k => α k = true).card = 2 ∧
        (univ.filter fun k => β k = true).card = 2 ∧
        (univ.filter fun k => γ k = true).card = 2 ∧
        (univ.filter fun k => (α k ^^ β k ^^ γ k) = true).card ≠ 2 ∧
        ¬ (0 < ε * (2 * ((univ.filter fun k => (α k ^^ β k ^^ γ k) = true).card : ℤ) - 4)) := by sorry

end FullHolant.Supplement
