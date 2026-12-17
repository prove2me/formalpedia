-- Prove2me | Theorems.hex_34.hex_84.Thm_WSSRobust_lemma_10
-- name    : WSSRobust.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:33.753397+00:00
-- url     : https://prove2.me/theorems/3484cfeb-57a1-5312-9026-321946065818
-- title:
--   Lemma 10 (only the spread of $h$ matters): $|\operatorname{Tr}[Ah]|\le\tfrac12\|A\|_1\operatorname{spread}(h)$
-- statement:
--   Let $A$ be Hermitian and traceless and $h$ Hermitian, on any finite-dimensional space. Then $|\operatorname{Tr}[Ah]|\le\tfrac12\|A\|_1\cdot\operatorname{spread}(h)$, where $\operatorname{spread}(h)=h_{\max}-h_{\min}$ (eq. (17)).
--
--   Differences from the source:
--   - encoding: |Tr[A h]| for d × d operators → complex modulus of Tr(A h) for matrices over any finite index type; reason: Tr(Ah) is real for Hermitian A, h; the finite index type is a relabeling of a basis
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Lemma 10, p. 10

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Lemma 10 (Only the spread of h matters), arXiv:2610.03582v3, p. 10, eq. (17). Let `A` be
Hermitian and traceless and `h` Hermitian (on any finite-dimensional space). Then
`|Tr[A h]| ≤ ½ ‖A‖₁ · spread(h)`. -/
theorem lemma_10 {ι : Type*} [Fintype ι] [DecidableEq ι] (A h : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hA0 : A.trace = 0) (hh : h.IsHermitian) :
    ‖(A * h).trace‖ ≤ 1 / 2 * traceNorm A * spread h := by sorry

end WSSRobust
