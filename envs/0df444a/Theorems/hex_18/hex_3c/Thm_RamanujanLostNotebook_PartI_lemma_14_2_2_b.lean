-- Prove2me | Theorems.hex_18.hex_3c.Thm_RamanujanLostNotebook_PartI_lemma_14_2_2_b
-- name    : RamanujanLostNotebook.PartI.lemma_14_2_2_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:47:44.36099+00:00
-- url     : https://prove2.me/theorems/183c25e2-6b7a-4697-98da-c0ab25255273
-- title:
--   Theta asymptotic with positive arguments
-- statement:
--   For all positive real m,n, as real q→1 from below, f(q^m,q^n) divided by √(2π/((m+n)|log q|)) tends to 1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.2.2, p. 311, eq. (14.2.7).

import Mathlib
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem lemma_14_2_2_b (m n : ℝ) (hm : 0 < m) (hn : 0 < n) :
    Filter.Tendsto (fun q : ℝ =>
      ramanujanTheta ((Real.rpow q m : ℂ)) ((Real.rpow q n : ℂ)) /
        ((Real.sqrt (2 * Real.pi / ((m + n) * |Real.log q|))) : ℂ))
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) := by sorry
end RamanujanLostNotebook.PartI
