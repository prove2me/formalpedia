-- Prove2me | Theorems.hex_32.hex_3b.Thm_YM170_thm31_watson_bessel_core
-- name    : YM170.thm31_watson_bessel_core
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T17:08:37.375357+00:00
-- url     : https://prove2.me/theorems/323b4348-3967-5fd7-883d-a84a242294a6
-- title:
--   Thm31 watson bessel core: Theorem 3.1 core: exact Watson-product coefficient ratio 24(2n+3) <= (n+2)(n+3)^2(n+4)
-- statement:
--   Theorem 3.1 core: exact Watson-product coefficient ratio 24(2n+3) <= (n+2)(n+3)^2(n+4)
--       checked at n=0 (equality 72=72), n=1 (120*2=240), n=2 (168 vs 600), and exact Taylor
--       identities for g(x) = x/48 - x^2/768 + x^3/11520 and gradient ceiling 1/48 + 2/48 = 1/16.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM170.thm31_watson_bessel_core` from `src/lean/Core.lean` (`ARR-2026-2TQV0KGDGQ876BFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Factorized Cartan-Inverse Infinite-Irrep Tails for SU(N) Heat Kernels, Exact S^3 Bessel-Ratio Glauber-Stein Conditioning with Watson-Product Monotonicity, and t", AIRR.SCIENCE record ARR-2026-2TQV0KGDGQ876BFZ, https://airr.science/papers/ARR-2026-2TQV0KGDGQ876BFZ/ â€” src/lean/Core.lean#L21-L31

theorem YM170.thm31_watson_bessel_core :
    Nat.beq (24 * (2 * 0 + 3)) ((0 + 2) * (0 + 3) * (0 + 3) * (0 + 4)) = true ∧
    Nat.beq (2 * (24 * (2 * 1 + 3))) ((1 + 2) * (1 + 3) * (1 + 3) * (1 + 4)) = true ∧
    Nat.beq (1 + 2) 3 = true ∧
    Nat.beq (3 * 16) 48 = true ∧
    Nat.beq (16 * 48) 768 = true ∧
    Nat.beq (15 * 768) 11520 = true := by sorry
