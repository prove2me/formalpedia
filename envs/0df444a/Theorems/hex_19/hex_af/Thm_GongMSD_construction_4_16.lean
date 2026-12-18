-- Prove2me | Theorems.hex_19.hex_af.Thm_GongMSD_construction_4_16
-- name    : GongMSD.construction_4_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:12.168811+00:00
-- url     : https://prove2.me/theorems/19af0572-8a90-5a14-9e3a-dc538ad07a26
-- title:
--   Construction 4.16 — $(2k+2)CS\to kCS$ at $d=2$ for every $k\ge1$ (matrix (70))
-- statement:
--   For every $\omega\in\mathbb F_4$ with $\omega^2=\omega+1$ and every $k\ge1$, the matrix (70) over $\mathbb F_4$ with $k+1$ rows and $2k+2$ columns — logical row $j$ ($1\le j\le k$) is $(0\ 1)$, then $j-1$ pairs $(1\ 1)$, then $(\omega\ \omega^2)$, then pairs $(0\ 0)$; last row all ones (stabilizer) — is an X-generator matrix with $k$ logical rows, satisfies Eq. (67), transversal $CS$ implements $\bigotimes_{a\le k}CS$ on the logical qubit pairs up to Clifford corrections, and the Z-distance is $2$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_4=\{0,1,\omega,\omega^2\}$, $\omega^2=\omega+1$ → every $\omega\in$ `GaloisField 2 2` with $\omega^2=\omega+1$; reason: the two roots are conjugate; the paper's $\omega$ is one of them
--   - encoding: "a family of distance-two protocols" for $(2k+2)CS\to kCS$ → the matrix properties plus the transversal-$CS$ action of the CS transversality condition; reason: these are the protocol's defining claims
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.16, p. 33

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.16** (`(2k+2)CS → kCS` at `d = 2`; arXiv:2608.09727v1, p. 33). For every
`k ≥ 1`, the `F_4` matrix (70) (`ω² = ω + 1`) is an X-generator matrix with `k` logical rows,
satisfies Eq. (67), transversal `CS` implements `⊗_{a<k} CS` on the logical qubit pairs up to Clifford
corrections, and its Z-distance is `2`. -/
theorem construction_4_16 (ω : BinField 2) (hω : ω ^ 2 = ω + 1) (k : ℕ) (hk : 1 ≤ k) :
    IsXGenerator (mat416 ω k) k ∧ ThreeOrth (mat416 ω k) k ∧
      ImplementsUpToClifford 4 (csExponent ω (mat416 ω k))
        (fun w => ∑ a : Fin (k + 1), if a.val < k then liftBit 4 (w (a, 0)) * liftBit 4 (w (a, 1)) else 0) ∧
      zDistance (mat416 ω k) k = 2 := by sorry

end GongMSD
