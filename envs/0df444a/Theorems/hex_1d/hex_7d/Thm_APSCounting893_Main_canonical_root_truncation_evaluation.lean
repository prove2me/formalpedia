-- Prove2me | Theorems.hex_1d.hex_7d.Thm_APSCounting893_Main_canonical_root_truncation_evaluation
-- name    : APSCounting893.Main.canonical_root_truncation_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:48:50.494219+00:00
-- url     : https://prove2.me/theorems/1d7d7dce-281d-58bf-8381-707e37696aee
-- title:
--   Actual canonical homotopy root truncation from original target coefficients
-- statement:
--   Suppose the original target coefficient oracle $F$ has bit language at counting level $j$ and uniform exponential representation heights. Native polynomial-time data supply the dimension $n=m+1$, positive initial degrees bounded by $d$, selected mixed-radix tuple, truncation order $M$, evaluation integer $a$, requested root coordinate and the actual boxed target coefficients, with positive queried denominators.
--
--   There is a total positive-denominator oracle $G$ with uniform exponential heights such that
--   $$\operatorname{Bits}(G)\in C_{j+334873}P,\qquad G(1^{161}x)=F(x).$$
--   For a valid tuple with $n+1\le|x|$, let $r$ be its actual canonical initial root and $g$ its actual initial system. For every target system $V$ of degree at most $d$, let $\rho$ be the actual formal homotopy root satisfying
--   $$\rho(0)=r,\qquad (1-t)g(\rho(t))+tV(\rho(t))=0.$$
--   At the requested coordinate $i$, the designated node computes
--   $$G_{\mathrm{value}}(x)=\bigl(\operatorname{trunc}_{M+1}\rho_i\bigr)(a).$$
--
--   The initial root, normalized coefficients and formal-root coefficient sum are all computed from the original target data. The claim assumes the stated mathematical formal root, not an oracle for any of its coefficients. This is the finite root-truncation evaluation needed in the actual resultant product.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemmas 5.4 and 5.9–5.11, printed pp. 34–39 (PDF pp. 36–41), and Lemma 5.12, printed pp. 39–40 (PDF pp. 41–42), using the computed root truncations in the actual resultant formula. https://arxiv.org/pdf/2602.17904. Supplies the complete root-evaluation step used by STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_root_truncation_evaluation
    (F m T d M a I : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+334873) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 161 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (rho : Fin (m x+1) → PowerSeries ℚ) (i : Fin (m x+1)),
        I x=i.val →
        (∀ k,(V k).totalDegree ≤ d x) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        (∀ k,PowerSeries.constantCoeff (rho k)=r k) →
        (∀ k,MvPolynomial.aeval rho
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          Polynomial.eval (a x : ℚ) (PowerSeries.trunc (M x+1) (rho i)) := by sorry
