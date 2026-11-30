-- Prove2me | Theorems.hex_26.hex_9b.Thm_CorrelatedAuctionComplexity_Main_MemL_spec_cube
-- name    : CorrelatedAuctionComplexity.Main.MemL.spec_cube
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:58.82935+00:00
-- url     : https://prove2.me/theorems/269bd64b-2aef-4039-8cef-aba1b1c4dddd
-- title:
--   The DFPA cube map is a Lipschitz self-map of the cube
-- statement:
--   Let $s$ be a valid DFPA instance and $\varepsilon>0$. The cube map $T_s=f\circ\rho$ maps $[0,1]^D$ into itself and is $L$-Lipschitz in the sup-norm with
--   $$L=\frac{8(n+2)(|B|+1)^3}{h},\qquad h=\frac{\min(\varepsilon,1)^2}{128\,|B|^3(|B|+1)},$$
--   and the grid size satisfies $M\ge1$.
--
--   These are the analytic hypotheses of the Sperner engine.
--
--   **Formalization Note** The list-level objects are those of the definition `CorrelatedAuctionComplexity_Main_MemL`; a DFPA instance is read from the packed natural-number list `nsOf s` of its binary encoding $s$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 4.7, proof of Lemma 16 (Nash's map is polynomially continuous)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem spec_cube (ε : ℚ) (hε : 0 < ε) (s : List Bool) (hs : (dAuctionSearch ε).valid s) :
    1 ≤ MOf ε s ∧ 0 ≤ LOf ε s ∧
    (∀ z : List ℚ, z.length = dimOf s → (∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
      ∀ i < dimOf s, 0 ≤ (cubeMap ε s z).getD i 0 ∧ (cubeMap ε s z).getD i 0 ≤ 1) ∧
    (∀ z z' : List ℚ, z.length = dimOf s → z'.length = dimOf s →
      (∀ i < dimOf s, 0 ≤ z.getD i 0 ∧ z.getD i 0 ≤ 1) →
      (∀ i < dimOf s, 0 ≤ z'.getD i 0 ∧ z'.getD i 0 ≤ 1) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ i < dimOf s, |z.getD i 0 - z'.getD i 0| ≤ δ) →
        ∀ i < dimOf s, |(cubeMap ε s z).getD i 0 - (cubeMap ε s z').getD i 0| ≤ LOf ε s * δ) := by sorry

end CorrelatedAuctionComplexity.Main.MemL
