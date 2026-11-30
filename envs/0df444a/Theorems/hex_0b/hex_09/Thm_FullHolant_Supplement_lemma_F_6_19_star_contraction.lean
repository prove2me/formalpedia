-- Prove2me | Theorems.hex_0b.hex_09.Thm_FullHolant_Supplement_lemma_F_6_19_star_contraction
-- name    : FullHolant.Supplement.lemma_F_6_19_star_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:37:54.153591+00:00
-- url     : https://prove2.me/theorems/0b0949c4-3374-5945-b22d-25e481f4f97d
-- title:
--   Theorem F.6.19 (proof) — on the exceptional support $S_\star$, the phase contraction of variables $3,5$ keeps only the two endpoints
-- statement:
--   This is the exceptional-orbit case in the proof of Theorem F.6.19 (Arity-six factorization from contractions).
--
--   Let $F$ be an arity-six Walsh tensor whose support is contained in the exceptional set of Equation (F.25),
--   $$S_\star=\{000000,\ 000011,\ 001100,\ 110011,\ 111100,\ 111111\}.$$
--   Contract variables $3$ and $5$ with the phase kernel $K^+(s)=\mathrm{diag}(1,-s)$ of Equation (F.17). Writing $y=(y_1,y_2,y_4,y_6)$ for the four remaining variables in order, the result is
--   $$(\partial^{K^+(s)}_{35}F)(y)=F(y;\,x_3=x_5=0)-s\,F(y;\,x_3=x_5=1).$$
--   Then
--   $$\partial^{K^+(s)}_{35}F=F_{000000}\,\delta_{0000}-s\,F_{111111}\,\delta_{1111}.$$
--   Only the two endpoints of $S_\star$ have $x_3=x_5$, so they are the only strings that contribute, and each output string has a unique lift.
--
--   Both endpoint coefficients are nonzero on the full support $S_\star$, so this contraction is nonzero with exactly two support points. That contradicts the four-point support required by $\mathcal B_N([4])$, which excludes the orbit of $S_\star$ in Theorem F.6.19.
--
--   **Formalization Note.** Strings are `Fin 6 → Bool` with variables $x_1,\dots,x_6$ indexed $0,\dots,5$. The output string $y$ is reinserted as $(y_1,y_2,b,y_4,b,y_6)$ with $b=x_3=x_5$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Theorem F.6.19 ('On S_star, contract variables 3, 5 with K+(s). Only the two endpoints have equal bits there, giving F_000000 delta_0000 - s F_111111 delta_1111, again with two nonzero entries and unique lifts.'), Equation (F.25), p.F-43 (PDF p.61); kernel K+(s) from Equation (F.17).

import Mathlib

set_option autoImplicit false

open Finset

namespace FullHolant.Supplement

theorem lemma_F_6_19_star_contraction (F : (Fin 6 → Bool) → ℂ) (s : ℂ)
    (hsupp : ∀ x, F x ≠ 0 → x ∈ ({![false, false, false, false, false, false],
      ![false, false, false, false, true, true], ![false, false, true, true, false, false],
      ![true, true, false, false, true, true], ![true, true, true, true, false, false],
      ![true, true, true, true, true, true]} : Finset (Fin 6 → Bool)))
    (y : Fin 4 → Bool) :
    F ![y 0, y 1, false, y 2, false, y 3] - s * F ![y 0, y 1, true, y 2, true, y 3] =
      (if y = ![false, false, false, false] then F ![false, false, false, false, false, false]
        else 0) -
      s * (if y = ![true, true, true, true] then F ![true, true, true, true, true, true] else 0) := by sorry

end FullHolant.Supplement
