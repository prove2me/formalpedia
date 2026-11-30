-- Prove2me | Theorems.hex_01.hex_d8.Thm_APSCounting893_Main_finite_homotopy_truncation_value
-- name    : APSCounting893.Main.finite_homotopy_truncation_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:26:50.568006+00:00
-- url     : https://prove2.me/theorems/01d86030-9465-5046-93f2-f10bca21d6ee
-- title:
--   Truncate the actual finite homotopy product and then evaluate at one
-- statement:
--   Let $F$ be a positive rational-node oracle at counting level $j$, with uniform exponential representation heights. Native polynomial-time data supply the dimension $N$, positive degrees, factor-degree bound $K$, truncation order $M$, and addresses of actual base and factor values at every positive integer.
--
--   There is one positive oracle $G$, with uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+32154}P,\qquad G(1^{15}x)=F(x).$$
--   For valid input dimension and actual polynomials $b,f_{k,t}$ with degrees at most $1,K$, form
--   $$P=b^{\prod_{i=1}^N d_i}\prod_{k=0}^{N-1}
--   \left(\prod_{t<\prod_{i=0}^k d_i}f_{k,t}\right)^{\prod_{i=k+2}^N d_i}.$$
--   The designated node computes
--   $$v_G(x)=\left.\operatorname{trunc}_{M+1}P\right|_{t=1}
--   =\sum_{k=0}^{M}[t^k]P.$$
--
--   The product is interpolated and its retained coefficients are summed. This keeps the outer truncation before evaluation at one, as required by the actual homotopy resultant recovery identity.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, proof of Lemma 5.12, printed p. 40 (PDF p. 42), whose final circuit sums the coefficients of t^i for i at most the resultant degree after interpolating the finite homotopy product. https://arxiv.org/pdf/2602.17904. Implements the final finite-product step in STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.finite_homotopy_truncation_value
    (F N K M : Word → ℕ) (degree : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hK : ComputableTidilyInPolyTime K encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+32154) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 15 true++x)=F x) ∧
      ∀ (x : Word) (b : Polynomial ℚ) (f : ℕ → ℕ → Polynomial ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        b.natDegree ≤ 1 →
        (∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) → (f k t).natDegree ≤ K x) →
        (∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue F (base y)=b.eval ((v : ℚ)+1) ∧
          ∀ k,k < N x → ∀ t,t < (∏ i : Fin (k+1),degree (x,i.val)) →
            rationalNodeValue F (factor (y,(k,t)))=(f k t).eval ((v : ℚ)+1)) →
        let P : Polynomial ℚ:=b^(∏ k∈Finset.range (N x),degree (x,k+1))*
          ∏ k∈Finset.range (N x),
            (∏ t : Fin (∏ i : Fin (k+1),degree (x,i.val)),f k t.val)^
              (∏ l∈Finset.Ico (k+2) (N x+1),degree (x,l))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval 1 (PowerSeries.trunc (M x+1) (P : PowerSeries ℚ)) := by sorry
