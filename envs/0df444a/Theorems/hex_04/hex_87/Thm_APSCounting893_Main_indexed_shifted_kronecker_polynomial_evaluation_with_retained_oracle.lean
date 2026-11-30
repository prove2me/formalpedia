-- Prove2me | Theorems.hex_04.hex_87.Thm_APSCounting893_Main_indexed_shifted_kronecker_polynomial_evaluation_with_retained_oracle
-- name    : APSCounting893.Main.indexed_shifted_kronecker_polynomial_evaluation_with_retained_oracle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:04:41.00905+00:00
-- url     : https://prove2.me/theorems/0487d691-c293-46f2-92d6-193dbb8e9367
-- title:
--   Uniform polynomial evaluation at indexed shifted Kronecker points
-- statement:
--   Let $F$ be a natural-number oracle with bit language at level $j$ and uniform exponential representation heights. Native polynomial-time maps give the dimension $n(x)$, box bound $B(x)$, grid base $a(x)$, and exponent-coordinate map $I(x,i)$. Separate native raw addresses select positive rational coefficient packets and positive rational shift-coordinate packets from $F$.
--
--   There is one positive rational-node oracle $G$, with uniform exponential representation heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+22209}P,\qquad G(1^{12}x)=F(x).$$
--   Let $p\in\mathbb Q[Z_0,\ldots,Z_{n(x)-1}]$ have every support exponent below $B(x)$ in each coordinate. Suppose the coefficient packets agree with its actual coefficients on the full box, $n(x)\le|x|$, and $I(x,i)\le|x|$ for every coordinate. Then the designated output is the actual evaluation
--   $$\operatorname{value}_G(\operatorname{node}(x,\varnothing))
--   =p\left(\left(a(x)^{B(x)^{I(x,i)}}+r_i(x)\right)_{i<n(x)}\right).$$
--
--   The exponent-coordinate indexing and shift-coordinate indexing are separate. In particular $I(x,i)=i+1$ reserves exponent coordinate zero for the homotopy parameter, while retaining the original affine root coordinates. No explicit short representation of these evaluation points is required.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 3.3, printed p. 20 (PDF p. 22), and Definition 5.8 and Lemma 5.10, printed pp. 36–38 (PDF pp. 38–40): Kronecker evaluation combined with the shifted affine variables in the parameter-dependent homotopy. https://arxiv.org/pdf/2602.17904. The native coordinate map, explicit hierarchy increase and retained oracle implement the separation of the parameter coordinate from affine coordinates. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.indexed_shifted_kronecker_polynomial_evaluation_with_retained_oracle
    (F : Word → ℕ) (n B a : Word → ℕ) (index : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen rootMag rootSign rootDen : Word × ℕ → Word)
    (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits encNat) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits encNat) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits encNat) encBits)
    (hRootMag : ComputableTidilyInPolyTime rootMag (encPair encBits encNat) encBits)
    (hRootSign : ComputableTidilyInPolyTime rootSign (encPair encBits encNat) encBits)
    (hRootDen : ComputableTidilyInPolyTime rootDen (encPair encBits encNat) encBits)
    (hCoeffPositive : ∀ x i,0 < F (coeffDen (x,i)))
    (hRootPositive : ∀ x i,0 < F (rootDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22209) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ),
        n x ≤ x.length →
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(n x)),
          (if (F (coeffSign (x,t.val))).testBit 0 then -(F (coeffMag (x,t.val)) : ℚ)
            else (F (coeffMag (x,t.val)) : ℚ))/(F (coeffDen (x,t.val)) : ℚ)=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        (∀ i : Fin (n x),index (x,i.val) ≤ x.length) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (n x)=>
            (a x : ℚ)^((B x)^index (x,i.val))+
            (if (F (rootSign (x,i.val))).testBit 0 then -(F (rootMag (x,i.val)) : ℚ)
              else (F (rootMag (x,i.val)) : ℚ))/(F (rootDen (x,i.val)) : ℚ)) p := by sorry
