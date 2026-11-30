-- Prove2me | Theorems.hex_3f.hex_c2.Thm_ExactKMeans_ProductReduction_lemma_17_geometry
-- name    : ExactKMeans.ProductReduction.lemma_17_geometry
-- status  : Proved
-- author  : @milia
-- created : 2026-11-29T10:34:57.52213+00:00
-- url     : https://prove2.me/theorems/3fc2c1dd-83c2-5f8b-80af-e65706469a7f
-- title:
--   Lemma 17, geometric part — key positions and their bounds
-- statement:
--   Use the Section 5 normalization: $a,b\ge1$, $ab\ge2$, odd $t\ge3$, $N=abt$, $\delta=N^{-5}$, the angle $\alpha$ and radius $r$ of the construction, $\beta=\arcsin\frac1{4a^2\sqrt b}$ and $\theta_i=\arcsin\frac{i+1}{a^2}$. In $\mathbb R^{2b+1}$ with standard frame $e_j,e_j^\perp$ ($j<b$) and axis $\hat e$, selector $i$ has origin $O_i=4(i+1)\hat e$, local frame vectors $E_{ij},E^\perp_{ij}$ and mean direction $\bar E^\perp_i$ (Definition 4). For a state $s$ write $\varphi(s)=2\big(s-\tfrac{t-1}2\big)\alpha$ and $\rho_i(j,s)=-\sin\varphi(s)\,E_{ij}+\cos\varphi(s)\,E^\perp_{ij}$.
--
--   A candidate is a pair of vertices $(i',j',s')$, $(i'',j'',s'')$ with $(i',j')$ of smaller color rank than $(i'',j'')$; then $i'\le i''$. Put $\Delta=i''-i'$.
--
--   For every candidate, the key positions $y=\mathrm{key}(+)$, $z=\mathrm{key}(-)$ satisfy:
--
--   1. $(y,z)$ is a key pair: both satisfy the key equations (12)–(14) and the key bounds;
--   2. $\|y\|,\|z\|\le N^3$;
--   3. if $i'<i''$, then $\|y-O_i\|,\|z-O_i\|\le13a^2\sqrt b\,(i''-i')$ for $i\in\{i',i''\}$;
--   4. if $i'=i''$, then $\|y-O_i\|,\|z-O_i\|\le N\delta$.
--
--   This is the first conjunct of the formal statement of Lemma 17, i.e. everything except the computability assertion.
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 17, printed p. 38 (PDF 39)

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace ExactKMeans.ProductReduction

theorem lemma_17_geometry :
    ∀ (p : Parameters) (v : Candidate p),
      KeyPair p v (key p v true) (key p v false) ∧
      (∀ yz, ‖key p v yz‖ ≤ (p.N : ℝ)^3) ∧
      (∀ yz (i : Fin p.a), (i = v.1.1.1.1 ∨ i = v.1.2.1.1) →
        (v.1.1.1.1 < v.1.2.1.1 → ‖key p v yz - origin p i‖ ≤
          13 * (p.a : ℝ)^2 * Real.sqrt p.b * ((v.1.2.1.1.val : ℝ) - v.1.1.1.1.val)) ∧
        (v.1.1.1.1 = v.1.2.1.1 → ‖key p v yz - origin p i‖ ≤ p.N * p.delta)) := by
  sorry

end ExactKMeans.ProductReduction
