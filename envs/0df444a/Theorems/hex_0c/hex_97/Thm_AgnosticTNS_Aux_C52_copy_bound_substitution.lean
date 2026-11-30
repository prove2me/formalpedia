-- Prove2me | Theorems.hex_0c.hex_97.Thm_AgnosticTNS_Aux_C52_copy_bound_substitution
-- name    : AgnosticTNS.Aux.C52.copy_bound_substitution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:31:11.046349+00:00
-- url     : https://prove2.me/theorems/0c97a952-832f-5cec-9db9-a57edd13cea3
-- title:
--   Substituting (5.7) into (5.2) gives the copy bound (5.6) (Corollary 5.2)
-- statement:
--   This is the substitution in the proof of Corollary 5.2 of Caro–McHugh–Strelchuk (TTN tomography without an overlap promise), which turns the copy bound (5.2) of Corollary 5.1, run with $\vartheta=\epsilon$, into the explicit bound (5.6).
--
--   Let $n\ge1$, $d\ge2$, $\chi\ge1$, $b\in\mathbb N$ and $0<\epsilon\le1$, and let
--   $$
--   p_T=\max\Bigl\{1,\Bigl\lceil\log_d\frac{2048\,n^2\chi}{\epsilon^2}\Bigr\rceil\Bigr\}
--   $$
--   as in (5.3) with $\min\{\epsilon,\vartheta\}=\epsilon$. Then
--   $$
--   \frac{n^5\chi^2}{\epsilon^5}\,d^{\,2(1+bp_T)}\ \le\ 2048^{2b}\,\frac{d^{\,2+2b}\,n^{\,5+4b}\,\chi^{\,2+2b}}{\epsilon^{\,5+4b}} .
--   $$
--   The left side is the leading term of (5.2) at $\vartheta=\epsilon$, and the right side is the main term of (5.6) with an explicit constant depending only on $b$. The proof uses (5.7), $d^{p_T}\le 2048\,d\,n^2\chi/\epsilon^2$.
--
--   **Formalization Note** The ceiling logarithm is `Nat.clog d ⌈·⌉₊`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.2 and its proof, Eqs. (5.2), (5.3), (5.6), (5.7), pp.39-40

import Mathlib

namespace AgnosticTNS.Aux.C52

theorem copy_bound_substitution (n d χ b : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    (n : ℝ) ^ 5 * (χ : ℝ) ^ 2 / ε ^ 5 *
        (d : ℝ) ^ (2 * (1 + b * max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / ε ^ 2⌉₊))) ≤
      2048 ^ (2 * b) * (d : ℝ) ^ (2 + 2 * b) * (n : ℝ) ^ (5 + 4 * b) * (χ : ℝ) ^ (2 + 2 * b) /
        ε ^ (5 + 4 * b) := by sorry

end AgnosticTNS.Aux.C52
