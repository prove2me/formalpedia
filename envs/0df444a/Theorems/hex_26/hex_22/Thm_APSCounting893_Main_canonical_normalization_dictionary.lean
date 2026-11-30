-- Prove2me | Theorems.hex_26.hex_22.Thm_APSCounting893_Main_canonical_normalization_dictionary
-- name    : APSCounting893.Main.canonical_normalization_dictionary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:48:49.799111+00:00
-- url     : https://prove2.me/theorems/26226127-47b8-5592-99c5-794cce9978fd
-- title:
--   One computed dictionary for every normalized coefficient and initial coordinate
-- statement:
--   Let the original target coefficient oracle $F$ have bit language at level $j$ and uniform exponential representation heights. Ordinary polynomial-time machines supply the dimension, degree bound, positive initial degrees, selected tuple, and original boxed target coefficient addresses, whose denominators are positive.
--
--   There is one total positive-denominator oracle $G$, with uniform exponential heights, and ordinary polynomial-time address functions for initial coordinates and normalized coefficients, such that
--   $$\operatorname{Bits}(G)\in C_{j+209448}P,\qquad G(1^{99}x)=F(x).$$
--   For every valid tuple with $n+1\le|x|$, degree bounds $d_i\le d$ and $\deg V_i\le d$, let $r$ be its actual initial root and put
--   $$Q(t,X)=J^{-1}\bigl((1-t)g(X+r)+tV(X+r)\bigr),$$
--   using the actual initial Jacobian $J$. The coordinate addresses give $r_k$. The coefficient addresses, supplied with row $k$ and packed joint exponent $\sum_l e_l(d+2)^l$, give
--   $$[t^{e_0}X_0^{e_1}\cdots X_{n-1}^{e_n}]Q_k$$
--   for every exponent whose coordinates are below $d+2$.
--
--   All rows and coefficients are available in the same oracle and are computed from the original target data. This is the complete coefficient and initial-coordinate interface needed by the formal-root coefficient and truncation computations.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.4, Definition 5.8 and Lemmas 5.10–5.11, printed pp. 34–39 (PDF pp. 36–41): the actual initial coordinates and full coefficient table of the normalized system are inputs to the finite formal-root coefficient formula. https://arxiv.org/pdf/2602.17904. Supplies the actual data dictionary used in STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_normalization_dictionary
    (F m T d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (root : Word × ℕ → Word) (C D : ℕ),
      AtCHLevel (j+209448) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 99 true++x)=F x) ∧
      ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits ∧
      ComputableTidilyInPolyTime root (encPair encBits encNat) encBits ∧
      ∀ (x : Word) (hLength : m x+2 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hDegrees : ∀ k : Fin (m x+1),degree (x,k.val) ≤ d x)
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ),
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
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
          MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
        let H : Fin (m x+1) → MvPolynomial (Fin (m x+1)) (Polynomial ℚ):=fun k=>
          (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k)
        let Q:=shiftScalePolynomialSystem H (fun k=>Polynomial.C (r k))
          (Matrix.of (fun a b=>Polynomial.C (J⁻¹ a b)))
        (∀ k : Fin (m x+1),rationalNodeValue G (root (x,k.val))=r k) ∧
        ∀ (k : Fin (m x+1)) (e : Fin (m x+2) →₀ ℕ),
          (∀ l,e l < d x+2) →
          rationalNodeValue G (coeff (x,(k.val,∑ l : Fin (m x+2),e l*(d x+2)^l.val)))=
            (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun l : Fin (m x+1)=>MvPolynomial.X l.succ) (Q k)).coeff e := by sorry
