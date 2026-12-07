-- Prove2me | Theorems.hex_02.hex_da.Thm_CityToy_main
-- name    : CityToy.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T17:56:53.638734+00:00
-- url     : https://prove2.me/theorems/02da9202-1ae0-5423-9ed5-4a54dca8b368
-- title:
--   The permuted puzzles toy conjecture is false
-- statement:
--   Let $(F_\lambda)_{\lambda\in\mathbb N}$ be a family of finite fields with $|F_\lambda|=\Theta(\lambda^2)$: there are $c,N$ such that for all $\lambda\ge N$,
--   $$\lambda^2\le c\,|F_\lambda|\quad\text{and}\quad|F_\lambda|\le c\,\lambda^2.$$
--   Then the Toy Conjecture fails for $(F_\lambda)$: some polynomial-size circuit family distinguishes $\lambda^{100}$ permuted graphs of uniform polynomials of degree $\le\lambda$ from $\lambda^{100}$ permuted graphs of uniform functions with non-negligible advantage.
--
--   This refutes BIPW17's Toy Conjecture 4.6 in its parameter regime $q\approx\lambda^2$. It does not touch the full permuted Reed–Muller assumption behind the doubly efficient PIR constructions, which remains open.
--
--   **Formalization Note** The conjecture is stated against non-uniform circuit families, so the theorem refutes that version. The distinguisher built in the proof is the uniform rank test.
-- source:
--   K. Blackwell, M. Wootters, A Note on the Permuted Puzzles Toy Conjecture, https://arxiv.org/abs/2108.07885 (rank attack); E. Boyle, J. Holmgren, F. Ma, M. Weiss, On the Security of Doubly Efficient PIR, https://eprint.iacr.org/2021/1113 (independent attack); E. Boyle, Y. Ishai, R. Pass, M. Wootters, Can We Access a Database Both Locally and Privately?, TCC 2017, https://eprint.iacr.org/2017/567 (Toy Conjecture 4.6)

import Definitions.hex_d5.hex_ca.Def_CityToy

namespace CityToy

/-- **The BIPW17 toy conjecture is false.** For every family of finite fields with
`|F λ| = Θ(λ²)`, some polynomial-size arithmetic circuit family distinguishes `λ¹⁰⁰` permuted
graphs of uniform degree-`≤ λ` polynomials from those of uniform functions with
non-negligible advantage. (The conjecture is refuted against non-uniform circuit families;
the distinguisher used in the proof is the uniform rank test.) -/
theorem main (FF : FieldFamily)
    (hq : ∃ c N : ℕ, ∀ l ≥ N, l ^ 2 ≤ c * Fintype.card (FF.F l) ∧
      Fintype.card (FF.F l) ≤ c * l ^ 2) :
    ¬ ToyConj FF := by
  sorry

end CityToy
