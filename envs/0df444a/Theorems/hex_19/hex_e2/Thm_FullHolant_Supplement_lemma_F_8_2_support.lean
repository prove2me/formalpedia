-- Prove2me | Theorems.hex_19.hex_e2.Thm_FullHolant_Supplement_lemma_F_8_2_support
-- name    : FullHolant.Supplement.lemma_F_8_2_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:53:24.079124+00:00
-- url     : https://prove2.me/theorems/19e2a48f-17af-54aa-8300-02e53515e6c3
-- title:
--   Lemma F.8.2 (support facts) — a six-string quaternary is not a product of anti-diagonal binaries
-- statement:
--   Let $h$ be a quaternary signature that is nonzero on all six strings of Hamming weight two, as for the two-copy gadget of Lemma F.8.2, whose weight-two entries are $(ab, c_1, c_2, c_3, c_4, ab)$ with $abc_1c_2c_3c_4 \ne 0$.
--
--   1. $h$ is not a tensor product of two anti-diagonal binaries. More precisely, for every pairing of the four variables into $\{\sigma(0),\sigma(1)\}$ and $\{\sigma(2),\sigma(3)\}$, and all binaries $g_1, g_2$ with $g_i(0,0) = g_i(1,1) = 0$,
--   $$h(x) \ne g_1(x_{\sigma(0)}, x_{\sigma(1)})\, g_2(x_{\sigma(2)}, x_{\sigma(3)})$$
--   for some input $x$.
--   2. The supported strings satisfy the xor identities
--   $$1100 \oplus 1010 \oplus 0110 = 0000, \qquad 0011 \oplus 0101 \oplus 1001 = 1111.$$
--
--   The first item says $h$ lies outside the class $\mathcal B^\times$. The two identities rule out, respectively, the positive and the negative sign in the support clause of EO-tractability. Together they show that $\{h\}$ is not EO-tractable.
--
--   **Formalization Note.** Strings are `Fin 4 → Bool`, and the weight-two hypothesis is stated with the cardinality of the set of `true` coordinates. Item 1 is proved for all pairings and does not need $g_1, g_2$ to be nonsingular.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.8.2 ('The signature h is not a tensor product of two nonsingular anti-diagonal binaries. Moreover, its supported triples include 1100⊕1010⊕0110 = 0000, 0011⊕0101⊕1001 = 1111') and its proof ('A quaternary member of B× has exactly four supported strings, so the six-string support excludes membership in this class'), p.F-56–F-57 (PDF p.74–75).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_8_2_support (h : (Fin 4 → Bool) → ℂ)
    (hsupp : ∀ x : Fin 4 → Bool, (Finset.univ.filter (fun k => x k = true)).card = 2 → h x ≠ 0) :
    (∀ (σ : Equiv.Perm (Fin 4)) (g₁ g₂ : Bool → Bool → ℂ),
        g₁ false false = 0 → g₁ true true = 0 → g₂ false false = 0 → g₂ true true = 0 →
        h ≠ fun x => g₁ (x (σ 0)) (x (σ 1)) * g₂ (x (σ 2)) (x (σ 3))) ∧
    ((fun k : Fin 4 => ![true, true, false, false] k ^^ ![true, false, true, false] k ^^
        ![false, true, true, false] k) = fun _ => false) ∧
    ((fun k : Fin 4 => ![false, false, true, true] k ^^ ![false, true, false, true] k ^^
        ![true, false, false, true] k) = fun _ => true) := by sorry

end FullHolant.Supplement
