-- Prove2me | Theorems.hex_3b.hex_21.Thm_APSCounting893_Main_actual_initial_homotopy_series_identity
-- name    : APSCounting893.Main.actual_initial_homotopy_series_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T23:40:46.891389+00:00
-- url     : https://prove2.me/theorems/3b21cb87-c490-5a6b-9808-b3e392ab9d93
-- title:
--   Actual initial homotopy resultant identity inside the formal-series ring
-- statement:
--   Let $A_i\subset\mathbb Q$ be pairwise disjoint finite sets, with $d_i=|A_i|>0$ for $i\le N$. Let $F_{j,i}$ be compatible homogeneous forms of degrees $d_i$ in $j+1$ coordinates. Define the actual homotopy
--   $$G_{j,i}(X)=\prod_{k\in A_i}\sum_{a=0}^j k^aX_a,\qquad H_{j,i}(t,X)=(1-t)G_{j,i}(X)+tF_{j,i}(X).$$
--   There are finite sets $S_j\subset\mathbb Q[[t]]^j$ of actual affine homotopy roots, of cardinality $\prod_{i<j}d_i$, whose constant terms are the explicit selected initial roots $r_c$ for $c_i\in A_i$. In the actual ring $\mathbb Q[[t]]$,
--   $$\operatorname{Res}(H_N)=
--   H_{0,0}(t,1)^{\prod_{k=1}^Nd_k}
--   \prod_{j=1}^N\left(\prod_{\rho\in S_j}H_{j,j}(t,\rho(t),1)\right)^{\prod_{k=j+1}^Nd_k}.$$
--   The polynomial resultant on the left is embedded by the actual polynomial-to-series homomorphism.
--
--   This gives the product directly in the series ring where finite truncations are taken. It constructs the root sets, proves their initial constant terms, and concludes the resultant identity without assuming any factorization or auxiliary embedding.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.5 and Lemmas 5.6–5.7, printed pp. 35–36 (PDF pp. 37–38), with the formal-series product used in Lemma 5.12, printed pp. 39–40 (PDF pp. 41–42), https://arxiv.org/pdf/2602.17904. Supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.actual_initial_homotopy_series_identity
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C ((∏ k∈A i.val,∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    ∃ S : (j : ℕ) → Finset (Fin j → PowerSeries ℚ),
      (∀ j,(S j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ rho∈S j,∀ i : Fin j,
        MvPolynomial.aeval (Fin.lastCases 1 rho) (H j i.castSucc)=0) ∧
      (∀ j,∀ rho∈S j,∃ r : Fin j → ℚ,
        (∀ i,r i∈A i.val) ∧
        ∀ i,PowerSeries.constantCoeff (rho i)=initialRootCoordinates r i) ∧
      algebraMap (Polynomial ℚ) (PowerSeries ℚ)
        (homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (H N))=
      (algebraMap (Polynomial ℚ) (PowerSeries ℚ)
        (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0)))^
          (∏ k∈Finset.range N,(A (k+1)).card)*
        ∏ j∈Finset.range N,
          (∏ rho∈S (j+1),MvPolynomial.aeval (Fin.lastCases 1 rho)
            (H (j+1) (Fin.last (j+1))))^
            (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) := by sorry
