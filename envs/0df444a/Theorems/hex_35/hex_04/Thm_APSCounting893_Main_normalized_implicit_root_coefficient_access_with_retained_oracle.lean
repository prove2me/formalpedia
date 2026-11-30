-- Prove2me | Theorems.hex_35.hex_04.Thm_APSCounting893_Main_normalized_implicit_root_coefficient_access_with_retained_oracle
-- name    : APSCounting893.Main.normalized_implicit_root_coefficient_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:41:07.400155+00:00
-- url     : https://prove2.me/theorems/3504fe49-ebf0-4b6d-ae53-874584a8c19f
-- title:
--   Uniform access to actual normalized formal-root coefficients
-- statement:
--   Let $F$ be a positive rational-node oracle with natural-number bit language at counting level $j$ and uniform exponential representation heights. Native polynomial-time functions specify the dimension $n$, degree bound $d$, coefficient index $N$, selected affine component and addresses of joint polynomial coefficients.
--
--   There is a positive rational-node oracle $G$, with uniform exponential representation heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+98781}P,\qquad G(1^{51}x)=F(x).$$
--   Suppose $n+1\le|x|$, and let $H_0,\ldots,H_{n-1}\in\mathbb Q[t,X_0,\ldots,X_{n-1}]$ have degrees at most $d+1$, zero constant terms, and affine Jacobian equal to the identity at the origin. Let $\rho\in\mathbb Q[[t]]^n$ be an actual formal root:
--   $$\rho(0)=0,\qquad H(t,\rho(t))=0.$$
--   If the original packets give all actual joint coefficients of $H$ on the coordinate box below $d+2$, then for the selected component $i$,
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))
--   =[t^{N(x)}]\rho_i(t).$$
--
--   The construction computes the actual bounded implicit-function coefficient sum, including its signs, weight restriction and packed exponent queries. It applies at every nonnegative coefficient index, including zero, without assuming a root-coefficient oracle.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.9, printed p. 36 (PDF p. 38), and Lemma 5.11 proof, printed pp. 38–39 (PDF pp. 40–41), constructing coefficients of the actual normalized formal root from the bounded implicit-function sum. https://arxiv.org/pdf/2602.17904. The finite binary query machines and explicit retained counting-level increase implement this step for Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.normalized_implicit_root_coefficient_access_with_retained_oracle
    (F n d N I : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+98781) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 51 true++x)=F x) ∧
      ∀ (x : Word) (H : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ)
        (rho : Fin (n x) → PowerSeries ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(H k).totalDegree ≤ d x+1) →
        (∀ k,(H k).coeff 0=0) →
        (∀ k l : Fin (n x),(H k).coeff (Finsupp.single l.succ 1)=if k=l then 1 else 0) →
        (∀ k,PowerSeries.constantCoeff (rho k)=0) →
        (∀ k,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H k)=0) →
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (H k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=PowerSeries.coeff (N x) (rho i) := by sorry
