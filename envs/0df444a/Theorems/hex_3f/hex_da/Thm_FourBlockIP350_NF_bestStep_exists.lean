-- Prove2me | Theorems.hex_3f.hex_da.Thm_FourBlockIP350_NF_bestStep_exists
-- name    : FourBlockIP350.NF.bestStep_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:49:44.913155+00:00
-- url     : https://prove2.me/theorems/3fdad402-c26e-4f47-9291-24c312654fd8
-- title:
--   A polynomial-time best-step oracle for generalized $n$-fold programs
-- statement:
--   There is a function `bs`, computable in polynomial time, that meets the best-step specification `BSSpec`. Take a bounded generalized $n$-fold program with $K\times K$ blocks whose entries are bounded by $\Delta$, a point $z$ of its box $[\ell,u]$, a step length $\lambda>0$, an $\ell_1$ bound $G$, and a padding of length at least $\mathrm{dpNeed}(K,\Delta,G)$. On these inputs `bs` returns $(c^\top g,g)$ for an optimal solution $g$ of
--   $$\min\{c^\top g:\ \|g\|_1\le G,\ Eg=0,\ \ell\le z+\lambda g\le u\}.$$
--
--   The running time is polynomial in the size of the input including the padding. Since the padding has length $f(K,\Delta,G)$, this is the fixed-parameter step that the Graver-best augmentation of Theorem 2.8 needs in every round.
--
--   **Formalization Note** Running time is certified in the `Automatic.Poly` calculus. `BS`, `BSSpec` and `dpNeed` come from the definitions `FourBlockIP350_NF_Alg` and `FourBlockIP350_NF_Spec`.
-- source:
--   Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5; Graver-best augmentation for generalized n-fold IPs: Eisenbrand–Hunkenschröder–Klein, arXiv:1802.06289, Section 3

import Mathlib
import Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec

namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
theorem bestStep_exists : ∃ bs : BS, Automatic.Poly bs ∧ BSSpec bs := by sorry

end FourBlockIP350.NF
