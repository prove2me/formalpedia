-- Prove2me | Theorems.hex_06.hex_99.Thm_APSCounting893_Main_canonical_initial_shifted_evaluation
-- name    : APSCounting893.Main.canonical_initial_shifted_evaluation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:26:11.941146+00:00
-- url     : https://prove2.me/theorems/06990fd3-b5d7-564e-bde7-c93d5de153d4
-- title:
--   Uniform shifted initial-system evaluation from native degree and tuple data
-- statement:
--   Let $F$ have bit language at counting level $j$ and uniform exponential representation heights. Suppose the dimension $n=m+1$, positive degrees, selected tuple code, requested equation index $k$, and interpolation integers $a,B$ are given by ordinary polynomial-time machines on binary words.
--
--   There is a total positive-denominator oracle $G$ with uniform exponential heights such that
--   $$\operatorname{Bits}(G)\in C_{j+59865}P,\qquad G(1^{27}x)=F(x).$$
--   On every valid tuple with $n\le |x|$, let $A_i=\{e_i+1,\ldots,e_i+d_i\}$ and let $r$ be the actual initial-system coefficient-vector root for the selected mixed-radix integers. Then the designated node computes
--   $$G_{\mathrm{value}}(x)=g_k\bigl((a^{B^{i+1}}+r_i)_{i<n}\bigr),$$
--   where $g_k$ is the actual initial affine equation associated with $A_k$.
--
--   The construction computes both the root coordinates and the shifted evaluation point; it requires no root-value or point-value oracle. The offset in the exponent reserves the zeroth Kronecker coordinate for the homotopy parameter in the normalized-system interpolation.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Lemma 5.4 for initial roots, and Lemma 5.10, printed pp. 37–38 (PDF pp. 39–40), evaluating the actual initial equations at x+r and constructing the normalized system. The Kronecker evaluation implements Lemmas 3.3–3.4, printed pp. 20–21 (PDF pp. 22–23). https://arxiv.org/pdf/2602.17904. Supports the actual normalized coefficient construction for STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.canonical_initial_shifted_evaluation
    (F m T row B a : Word → ℕ) (degree : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hRow : ComputableTidilyInPolyTime row encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+59865) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 27 true++x)=F x) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val))
        (k : Fin (m x+1)),row x=k.val →
        let u:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun i=>degree (x,i)
        let r:=initialRootCoordinates (fun i : Fin (m x+1)=>
          ((degreeOffset d i.val+(u i).val+1 : ℕ) : ℚ))
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun i : Fin (m x+1)=>(a x : ℚ)^((B x)^(i.val+1))+r i)
            (initialAffineSystemEquation (degreeInitialSet d k.val)) := by sorry
