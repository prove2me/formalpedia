-- Prove2me | Theorems.hex_04.hex_85.Thm_CaiZhuInfo_Matrix_rank_factorization_fiber
-- name    : CaiZhuInfo.Matrix.rank_factorization_fiber
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:56:29.994249+00:00
-- url     : https://prove2.me/theorems/0485fbab-cc91-4f7e-94e8-8431c0044826
-- title:
--   Full-row-rank factorizations of rank-$d$ matrices are equinumerous
-- statement:
--   Let $F$ be a finite field and let $1\le d\le t$ and $d\le s$. Write $\mathrm{FRR}(d,n)$ for the set of $d\times n$ matrices over $F$ of rank $d$ (full row rank). Then
--
--   1. for all $L\in\mathrm{FRR}(d,t)$ and $R\in\mathrm{FRR}(d,s)$ the product $L^\top R\in F^{t\times s}$ has rank $d$;
--   2. there is a positive integer $N$ such that every matrix $\Lambda\in F^{t\times s}$ of rank $d$ has exactly $N$ factorizations
--   $$\Lambda=L^\top R,\qquad L\in\mathrm{FRR}(d,t),\ R\in\mathrm{FRR}(d,s).$$
--
--   (In fact $N=|\mathrm{GL}_d(F)|$: the columns of $L^\top$ form an ordered basis of the column space of $\Lambda$, and then $R$ is determined.) Consequently, if $(L,R)$ is uniform on $\mathrm{FRR}(d,t)\times\mathrm{FRR}(d,s)$, then $L^\top R$ is uniform over the rank-$d$ matrices, which is how a uniform test of rank $d$ is factored in eq. (38).
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, proof of Theorem 1.2, §6.3 pp.21–22, eq. (38) and the following paragraph

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem rank_factorization_fiber {F : Type} [Field F] [Fintype F]
    (d t s : ℕ) (hd : 0 < d) (hdt : d ≤ t) (hds : d ≤ s) :
    (∀ L ∈ fullRowRankMatrices F d t, ∀ R ∈ fullRowRankMatrices F d s,
      (L.transpose * R).rank = d) ∧
    ∃ N : ℕ, 0 < N ∧ ∀ Λ : Mat F t s, Λ.rank = d →
      ((fullRowRankMatrices F d t ×ˢ fullRowRankMatrices F d s).filter
        fun LR => LR.1.transpose * LR.2 = Λ).card = N := by sorry

end CaiZhuInfo.Matrix
