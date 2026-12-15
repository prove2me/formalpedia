-- Prove2me | Theorems.hex_08.hex_be.Thm_PhotonicLXEB_proposition_10
-- name    : PhotonicLXEB.proposition_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:40.549485+00:00
-- url     : https://prove2.me/theorems/08bed382-7c62-5770-bf32-6b514eb9717d
-- title:
--   Proposition 10: $\operatorname{Tr}[\mathbb P_{2r}|\mathbf n_0\rangle\langle\mathbf n_0|^{\otimes2}]$ in closed form
-- statement:
--   For $1\le m$, $n\le m$ (so that the collision-free state $|\mathbf n_0\rangle=|1,\dots,1,0,\dots,0\rangle$ exists) and every integer $0\le r\le\lfloor n/2\rfloor$,
--   $$\operatorname{Tr}\big[\mathbb P_{2r}|\mathbf n_0\rangle\langle\mathbf n_0|^{\otimes2}\big]=2^{n-2r}\,\frac{2n-4r+1}{2n-2r+1}\,\frac{\binom nr}{\binom{2n-2r}{n-r}}.$$
--
--   Differences from the source:
--   - reading: |n₀⟩ with n photons in m modes (no explicit n ≤ m in the statement) → hypothesis n ≤ m; reason: the domain on which |n₀⟩ = |1,…,1,0,…,0⟩ exists (Eq. (8)); not an added restriction
--   - encoding: traces of operators on Sym^n(ℂ^m)^{⊗2} → Matrix.trace on (ℂ^m)^{⊗2n} of operators that vanish off Sym^n ⊗ Sym^n; reason: the operators are supported on the subspace, so the traces agree
-- source:
--   arXiv:2604.15258v2, Proposition 10, p. 33

import Mathlib
import Definitions.hex_ed.hex_58.Def_PhotonicLXEB_youngProj
import Definitions.hex_fe.hex_05.Def_PhotonicLXEB_outProb

open Matrix

namespace PhotonicLXEB

/-- **Proposition 10**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 10, Eq. (B39), p. 33. For the collision-free input `|n₀⟩ = |1, …, 1, 0, …, 0⟩`
(`n ≤ m`) and every `0 ≤ r ≤ ⌊n/2⌋`,
`Tr[P_{2r} |n₀⟩⟨n₀|^{⊗2}] = 2^{n−2r} (2n − 4r + 1)/(2n − 2r + 1) · C(n, r)/C(2n − 2r, n − r)`. -/
theorem proposition_10 (m n r : ℕ) (hm : 1 ≤ m) (hnm : n ≤ m) (hr : r ≤ n / 2) :
    (youngProj m n (2 * r) * otimes (n0proj m n) (n0proj m n)).trace =
      (((2 : ℝ) ^ (n - 2 * r) * ((2 * (n : ℝ) - 4 * r + 1) / (2 * (n : ℝ) - 2 * r + 1)) *
          ((Nat.choose n r : ℝ) / (Nat.choose (2 * n - 2 * r) (n - r) : ℝ)) : ℝ) : ℂ) := by sorry

end PhotonicLXEB
