-- Prove2me | Theorems.hex_02.hex_92.Thm_APSCounting893_Main_actual_homotopy_root_truncation_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.actual_homotopy_root_truncation_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:51:28.940872+00:00
-- url     : https://prove2.me/theorems/02925123-e890-496c-9b39-3923720d7086
-- title:
--   Uniform evaluation of actual homotopy-root truncations
-- statement:
--   Let $F$ be a positive rational-node oracle with bit language at level $j$ and uniform exponential representation heights. Native polynomial-time functions specify the dimension $n$, degree bound $d$, truncation order $M$, integer evaluation point $a$, selected component and coefficient addresses.
--
--   There is a positive rational-node oracle $G$, with uniform exponential representation heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+125425}P,\qquad G(1^{62}x)=F(x).$$
--   Let $U,V$ be rational polynomial systems of component degrees at most $d$, let $r$ be a simple actual zero of $U$, and let $\rho$ be an actual formal homotopy root:
--   $$\rho(0)=r,\qquad (1-t)U(\rho(t))+tV(\rho(t))=0.$$
--   Assume $n+1\le|x|$, the initial-coordinate packet represents $r_i$, and the original coefficient packets represent the actual normalized shift-and-scale system on the box below $d+2$. The designated output equals
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))
--   =\left(\sum_{k=0}^{M(x)}[t^k]\rho_i(t)\,t^k\right)\bigg|_{t=a(x)}.$$
--
--   The construction obtains each actual root coefficient through the uniform coefficient algorithm, then evaluates the finite truncation. This supplies the numerical root-truncation values used in the finite resultant product.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.11, printed pp. 38–39 (PDF pp. 40–41), constructing finite truncations of the actual formal homotopy roots; Lemma 5.12, printed pp. 39–40 (PDF pp. 41–42), then uses those truncations in the resultant product. https://arxiv.org/pdf/2602.17904. The fixed counting-level increase and retained oracle implement this step for Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.actual_homotopy_root_truncation_evaluation_with_retained_oracle
    (F n d M a I : Word → ℕ) (rootSource : Word → Word)
    (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hRootSource : ComputableTidilyInPolyTime rootSource encBits encBits)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+125425) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 62 true++x)=F x) ∧
      ∀ (x : Word) (U V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r : Fin (n x) → ℚ) (rho : Fin (n x) → PowerSeries ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(U k).totalDegree ≤ d x) → (∀ k,(V k).totalDegree ≤ d x) →
        (∀ k,MvPolynomial.eval r (U k)=0) →
        (Matrix.of (fun u v : Fin (n x)=>MvPolynomial.eval r (MvPolynomial.pderiv v (U u)))).det≠0 →
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue F (rootSource x)=r i →
        let A : Matrix (Fin (n x)) (Fin (n x)) ℚ:=
          Matrix.of (fun u v=>MvPolynomial.eval r (MvPolynomial.pderiv v (U u)))
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun u v=>Polynomial.C (A⁻¹ u v)))
        let P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ:=fun k=>MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun l : Fin (n x)=>MvPolynomial.X l.succ) (Q k)
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) (rho i)) := by sorry
