-- Prove2me | Theorems.hex_3a.hex_0a.Thm_APSCounting893_Main_actual_homotopy_root_coefficient_access_with_retained_oracle
-- name    : APSCounting893.Main.actual_homotopy_root_coefficient_access_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:44:27.55724+00:00
-- url     : https://prove2.me/theorems/3a0a18fd-3d7f-561b-8443-7edf8cf59061
-- title:
--   Uniform access to actual unshifted homotopy-root coefficients
-- statement:
--   Let $F$ be a positive rational-node oracle with bit language at level $j$ and uniform exponential representation heights. Native polynomial-time functions specify $n,d,N$, a selected component, an initial-coordinate address and normalized-polynomial coefficient addresses.
--
--   There is one positive rational-node oracle $G$, with uniform exponential representation heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+107665}P,\qquad G(1^{56}x)=F(x).$$
--   Let $U,V$ be rational polynomial systems of component degrees at most $d$. Suppose $r$ is an actual zero of $U$ and the actual Jacobian $J_U(r)$ is nonsingular. Let $\rho$ be an actual formal root of the homotopy:
--   $$\rho(0)=r,\qquad (1-t)U(\rho(t))+tV(\rho(t))=0.$$
--   Define the actual normalized system by
--   $$Q(t,X)=J_U(r)^{-1}\big((1-t)U(X+r)+tV(X+r)\big).$$
--   Assume $n+1\le|x|$, the initial-coordinate packet represents $r_i$, and the coefficient packets represent all actual joint coefficients of $Q$ on the box below $d+2$. Then
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))=[t^{N(x)}]\rho_i(t).$$
--
--   The construction computes the normalized formal-root coefficient and restores the initial coordinate exactly in degree zero. It uses the actual inverse Jacobian and actual shift-and-scale system, rather than an assumed root-coefficient formula.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8 and Lemma 5.9, printed p. 36 (PDF p. 38), and Lemma 5.11, printed pp. 38–39 (PDF pp. 40–41), including restoration of the initial root coordinate after computing the normalized zero-constant root. https://arxiv.org/pdf/2602.17904. The explicit fixed hierarchy increase and retained oracle implement this step for Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Basic
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.actual_homotopy_root_coefficient_access_with_retained_oracle
    (F n d N I : Word → ℕ) (rootSource : Word → Word)
    (coeff : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hRootSource : ComputableTidilyInPolyTime rootSource encBits encBits)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+107665) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 56 true++x)=F x) ∧
      ∀ (x : Word) (U V : Fin (n x) → MvPolynomial (Fin (n x)) ℚ)
        (r : Fin (n x) → ℚ) (rho : Fin (n x) → PowerSeries ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → I x=i.val →
        (∀ k,(U k).totalDegree ≤ d x) → (∀ k,(V k).totalDegree ≤ d x) →
        (∀ k,MvPolynomial.eval r (U k)=0) →
        (Matrix.of (fun a b : Fin (n x)=>MvPolynomial.eval r (MvPolynomial.pderiv b (U a)))).det≠0 →
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue F (rootSource x)=r i →
        let J : Matrix (Fin (n x)) (Fin (n x)) ℚ:=
          Matrix.of (fun a b=>MvPolynomial.eval r (MvPolynomial.pderiv b (U a)))
        let H : Fin (n x) → MvPolynomial (Fin (n x)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (U k)+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (J⁻¹ a b)))
        let P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ:=fun k=>MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun l : Fin (n x)=>MvPolynomial.X l.succ) (Q k)
        (∀ (k : Fin (n x)) (t : Fin ((d x+2)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=PowerSeries.coeff (N x) (rho i) := by sorry
