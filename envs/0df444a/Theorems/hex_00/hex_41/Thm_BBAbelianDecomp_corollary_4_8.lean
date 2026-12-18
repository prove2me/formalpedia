-- Prove2me | Theorems.hex_00.hex_41.Thm_BBAbelianDecomp_corollary_4_8
-- name    : BBAbelianDecomp.corollary_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:14.478509+00:00
-- url     : https://prove2.me/theorems/0041c985-23a1-58dd-b756-33ad0d84a915
-- title:
--   Corollary 4.8 — uniform sampling from $S$ gives a basis with norms $<e^{33m}$ w.p. $\ge1-2e^{-2m^2}$
-- statement:
--   Let $G$ be a finite Abelian group with $|G|\le2^n$, where $n\ge0$ is an integer. Fix a subgroup $K\le G$ and a subgroup $S\le G$ from which the random elements are sampled. Let $d\ge\lceil\sqrt n\rceil$ and $0\le b\le d$, and put $m=d+b\ge10$. Fix $w_1,\dots,w_b\in S$ before sampling, and choose $g_1,\dots,g_d$ independently and uniformly from $S$. Then, with probability at least $1-2e^{-2m^2}$ over the $g_i$, the lattice $L=\Phi^{-1}(K)$ has an integral basis $b_1,\dots,b_m$ with
--   $$\max_j\|b_j\|_2<e^{33m}.$$
--
--   This bound is used in the algorithm, both at initialization ($S=G$, $b=0$) and in each extension ($S=\langle H^+,w_1,\dots,w_b\rangle$).
--
--   Differences from the source: none.
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Corollary 4.8, p. 21 (PDF 21)

import Mathlib
import Definitions.hex_b7.hex_96.Def_BBAbelianDecomp_Character

namespace BBAbelianDecomp

/-- arXiv:2609.36480v2, Corollary 4.8, p. 21 (PDF 21). Let `|G| ≤ 2^n`, `K ≤ G`, `S ≤ G` the sampling
subgroup, `d ≥ ⌈√n⌉`, `0 ≤ b ≤ d`, `m = d + b ≥ 10`, and `w_1, …, w_b ∈ S` fixed. If
`g_1, …, g_d` are independent uniform elements of `S`, then with probability at least
`1 − 2e^{−2m²}` the lattice `L = Φ⁻¹(K)` has an integral basis `b_1, …, b_m` with
`max_j ‖b_j‖₂ < e^{33m}`. -/
theorem corollary_4_8 (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) (hG : Nat.card G ≤ 2 ^ n)
    (K S : AddSubgroup G) (d b : ℕ) (hd : ⌈Real.sqrt n⌉₊ ≤ d) (hb : b ≤ d) (hm : 10 ≤ d + b)
    (w : Fin b → G) (hw : ∀ l, w l ∈ S) :
    1 - 2 * Real.exp (-2 * ((d + b : ℕ) : ℝ) ^ 2) ≤
      probUnifSub S d (fun g => HasShortBasis (preLattice K (Sum.elim g w))
        (Real.exp (33 * ((d + b : ℕ) : ℝ)))) := by sorry

end BBAbelianDecomp
