-- Prove2me | Theorems.hex_2f.hex_e3.Thm_FoundationsML_MultiClass_ecoc_ova_allpairs_code_distance
-- name    : FoundationsML.MultiClass.ecoc_ova_allpairs_code_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:56:05.818489+00:00
-- url     : https://prove2.me/theorems/2fe3a90f-7da8-5ba2-a23f-e017b23baa2c
-- title:
--   Minimum code distance: $\rho=2$ (one-vs-all) and $\rho=(\binom k2-1)/2+1$ (all-pairs)
-- statement:
--   This computes the minimum row distance $\rho$ of the two classical output codes, the one-versus-all and one-versus-one (all-pairs) reductions of Section 9.4 viewed as ECOC codes. For rows $u,v$ with entries in $\{-1,0,+1\}$, the generalized Hamming distance is
--   $$
--   \Delta(u,v)=\sum_s\frac{1-u_sv_s}2 ,
--   $$
--   which counts $1$ for each column where the rows have opposite nonzero entries, $0$ where they agree and are nonzero, and $\tfrac12$ where at least one entry is zero. Let $k$ be the number of classes.
--
--   1. **One-versus-all code.** $M\in\{-1,+1\}^{k\times k}$ with $M(r,s)=+1$ if $s=r$ and $-1$ otherwise. For any two distinct classes $r\neq r'$,
--   $$
--   \Delta(M(r),M(r'))=2 .
--   $$
--   2. **All-pairs code.** Columns are indexed by the $\binom k2$ pairs $a<b$ of classes, with $M(r,(a,b))=+1$ if $r=a$, $-1$ if $r=b$, and $0$ otherwise. For any two distinct classes $r\neq r'$,
--   $$
--   \Delta(M(r),M(r'))=\frac{\binom k2-1}{2}+1 .
--   $$
--
--   Hence $\rho=2$ for the one-versus-all code and $\rho=\bigl(\binom k2-1\bigr)/2+1$ for the all-pairs code. In the ECOC training-error bound $c\,\bar\varepsilon/(\rho L(0))$, the ratio of code length to distance is therefore $c/\rho=k/2$ for one-versus-all, which grows with $k$, while for all-pairs it is close to the constant $2$.
-- source:
--   Allwein, Schapire, Singer (2000), Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 4, discussion after Eq. (6), pp. 121-122; OVA/OVO codes of Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed.), Sections 9.4.1-9.4.3

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_ova_allpairs_code_distance (k : ℕ) :
    (∀ r r' : Fin k, r ≠ r' →
      ∑ s : Fin k, (1 - (if r = s then (1 : ℝ) else -1) * (if r' = s then (1 : ℝ) else -1)) / 2
        = 2) ∧
    (∀ r r' : Fin k, r ≠ r' →
      ∑ s : {p : Fin k × Fin k // p.1 < p.2},
        (1 - (if r = s.1.1 then (1 : ℝ) else if r = s.1.2 then -1 else 0) *
          (if r' = s.1.1 then (1 : ℝ) else if r' = s.1.2 then -1 else 0)) / 2
        = ((k.choose 2 : ℕ) - 1 : ℝ) / 2 + 1) := by sorry

end FoundationsML.MultiClass
