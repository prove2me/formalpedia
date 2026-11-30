-- Prove2me | Theorems.hex_3c.hex_56.Thm_APSCounting893_Main_canonical_resultant_evaluation
-- name    : APSCounting893.Main.canonical_resultant_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:51:26.880194+00:00
-- url     : https://prove2.me/theorems/3c5670a2-20f5-5a86-a4e5-d371cdb59af5
-- title:
--   Actual homogeneous resultant evaluation from original coefficient tables
-- statement:
--   Let $F$ have its natural-number bit language at counting level $j$ and uniform exponential representation heights. Native polynomial-time machines supply a dimension $N$, common degree bound $d$, individual degrees $d_i$, and addresses of the original rational coefficient data. All queried coefficient denominators are positive.
--
--   There is one total positive oracle $G$, with uniform exponential heights, such that
--   $$\operatorname{Bits}(G)\in C_{j+442512}P,\qquad G(1^{204}x)=F(x).$$
--   On inputs with $N+1\le|x|$, positive degrees $d_i\le d$, and compatible homogeneous systems $U^{(s)}$ of their prescribed degrees, suppose the original coefficient table gives the actual coefficients of their affine specializations obtained by setting the last coordinate to one. Then the designated node computes
--   $$v_G(x)=\operatorname{Res}(U^{(N)}).$$
--
--   The construction computes the initial data, normalized system coefficients, actual root truncations, last-equation factors, full weighted product and final coefficient sum. The formal root family and resultant identity are supplied by the proved geometric construction. There is no separate assumed root, factor-value or resultant-factorization oracle.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemmas 5.4–5.12, printed pp. 34–40 (PDF pp. 36–42), and Corollary 5.13, printed p. 41 (PDF p. 43): compute the actual homogeneous resultant from its coefficient inputs using canonical homotopy roots and the finite product. https://arxiv.org/pdf/2602.17904. This is the original-coefficient resultant-evaluation core for STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_resultant_evaluation
    (F N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × (ℕ × ℕ)) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDenPositive : ∀ x s k t,0 < F (den (x,(s,(k,t))))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+442512) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 204 true++x)=F x) ∧
      ∀ (x : Word) (U : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ s,s ≤ N x → ∀ k,(U s k).IsHomogeneous (degree (x,k.val))) →
        (∀ s,s < N x → ∀ k : Fin (s+1),
          MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (U (s+1) k.castSucc)=U s k) →
        let P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ:=fun s k=>
          MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (U s k)
        (∀ (s : ℕ),s ≤ N x → ∀ (k : Fin (s+1)) (t : Fin ((d x+2)^s)),
          (if (F (sign (x,(s,(k.val,t.val))))).testBit 0 then
            -(F (mag (x,(s,(k.val,t.val)))) : ℚ) else (F (mag (x,(s,(k.val,t.val)))) : ℚ))/
            (F (den (x,(s,(k.val,t.val)))) : ℚ)=
              (P s k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          homogeneousResultant (fun k : Fin (N x+1)=>degree (x,k.val)) (U (N x)) := by sorry
