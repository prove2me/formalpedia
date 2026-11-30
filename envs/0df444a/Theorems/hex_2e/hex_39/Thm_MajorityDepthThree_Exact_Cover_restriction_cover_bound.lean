-- Prove2me | Theorems.hex_2e.hex_39.Thm_MajorityDepthThree_Exact_Cover_restriction_cover_bound
-- name    : MajorityDepthThree.Exact.Cover.restriction_cover_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:49.693822+00:00
-- url     : https://prove2.me/theorems/2e39c220-4e14-4a3d-b630-5fbd62de6596
-- title:
--   Lemma 5.12 for transversal families of CNFs
-- statement:
--   Let $F$ be a valid CNF on $V$, $|V|=n$, and let $\rho_1,\dots,\rho_k$ be restrictions with positive parts $P_i$ and negative parts $N_i$, with coefficients $\lambda_i\ge0$ and numbers $\omega_i$. Assume the coverage condition
--
--   $$\sum_{i:\ S\text{ compatible with }\rho_i}\lambda_i\,q^{|S\cap N_i|}\ge1\qquad(S\in\mathcal T(F))$$
--
--   and the residual bounds $C_{\mathcal T(F[\rho_i])}\le\omega_i\,p^{|V\setminus(P_i\cup N_i)|}$. Then
--
--   $$C_{\mathcal T(F)}\le\Big(\sum_{i=1}^k\lambda_i\,\omega_i\,2^{-|P_i|}q^{|N_i|}\Big)p^{n}.$$
--
--   This is Lemma 5.12 combined with the identification of residual families with transversal families of restricted formulas; it is the engine of every case of the proof of Theorem 5.15.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.14, Lemma 5.12

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

open scoped Classical

namespace MajorityDepthThree.Exact.Cover

theorem restriction_cover_bound {α : Type} [DecidableEq α] (V : Finset α) (F : CNF α)
    (hv : ValidCNF V F) {k : ℕ} (ρ : Fin k → Restriction V) (coeff ω : Fin k → ℝ)
    (hcoeff : ∀ i, 0 ≤ coeff i)
    (hcov : ∀ S ∈ transversals V F,
      1 ≤ ∑ i ∈ Finset.univ.filter (fun i => Compatible (transversals V F) (ρ i) S),
        coeff i * q ^ (S ∩ (ρ i).neg).card)
    (hres : ∀ i, coverValue (transversals (V \ (ρ i).support) (restrictCNF F (ρ i))) r q ≤
        ω i * p ^ (V \ (ρ i).support).card) :
    coverValue (transversals V F) r q ≤
      (∑ i, coeff i * ω i * (1 / 2 : ℝ) ^ (ρ i).pos.card * q ^ (ρ i).neg.card) *
        p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
