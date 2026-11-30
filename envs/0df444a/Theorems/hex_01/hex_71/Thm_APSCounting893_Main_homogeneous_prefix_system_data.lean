-- Prove2me | Theorems.hex_01.hex_71.Thm_APSCounting893_Main_homogeneous_prefix_system_data
-- name    : APSCounting893.Main.homogeneous_prefix_system_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:03:07.607527+00:00
-- url     : https://prove2.me/theorems/01712aeb-587f-58c4-8179-14bce9b707a6
-- title:
--   Compatible homogeneous prefix systems and their original coefficient addresses
-- statement:
--   Let $R$ be a commutative ring and let $F_0,\ldots,F_N\in R[X_0,\ldots,X_N]$ be homogeneous forms of respective degrees $d_0,\ldots,d_N$. There is a compatible prefix family
--   $$U^{(s)}_k=F_k(X_0,\ldots,X_s,0,\ldots,0),\qquad 0\le k\le s\le N,$$
--   whose top system is the original system, whose forms retain their prescribed homogeneous degrees, and which satisfies
--   $$U^{(s)}_k=U^{(s+1)}_k\big|_{X_{s+1}=0}.$$
--   If $P^{(s)}_k=U^{(s)}_k(X_0,\ldots,X_{s-1},1)$, then
--   $$[X^e]P^{(s)}_k=\begin{cases}[X^e X_s^{d_k-|e|}X_{s+1}^0\cdots X_N^0]F_k,&|e|\le d_k,\\0,&|e|>d_k.\end{cases}$$
--
--   Thus the actual affine coefficient tables of all recursive prefix systems are obtained directly from the original homogeneous coefficient table. No additional coefficient oracle or compatibility assumption is required. The total family is set to zero for stages above $N$, where no identities are requested.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, beginning of Section 5, printed p. 31 (PDF p. 33), definitions of F_(i,j), f_(i,j), and the vector F_j of restricted homogeneous forms before the recursive Poisson construction. The coefficient address is the direct homogeneous dehomogenization identity for those definitions. https://arxiv.org/pdf/2602.17904. Supplies the actual compatible prefix family used by STOC 2027 submission #893 Theorem 6.4.

import Theorems.hex_90.hex_22.Thm_APSCounting893_Main_homogeneous_affine_coefficient
set_option autoImplicit false

theorem APSCounting893.Main.homogeneous_prefix_system_data {R : Type} [CommRing R]
    (N : ℕ) (degree : ℕ → ℕ)
    (F : Fin (N+1) → MvPolynomial (Fin (N+1)) R)
    (hF : ∀ k,(F k).IsHomogeneous (degree k.val)) :
    ∃ U : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) R,
      U N=F ∧
      (∀ s,s ≤ N → ∀ k,(U s k).IsHomogeneous (degree k.val)) ∧
      (∀ s,s < N → ∀ k : Fin (s+1),
        MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (U (s+1) k.castSucc)=U s k) ∧
      ∀ (s : ℕ) (hs : s ≤ N) (k : Fin (s+1)) (e : Fin s →₀ ℕ),
        (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (U s k)).coeff e=
          if e.degree ≤ degree k.val then
            (F (Fin.castLE (Nat.add_le_add_right hs 1) k)).coeff
              ((e.mapDomain Fin.castSucc+Finsupp.single (Fin.last s) (degree k.val-e.degree)).mapDomain
                (Fin.castLE (Nat.add_le_add_right hs 1)))
          else 0 := by sorry
