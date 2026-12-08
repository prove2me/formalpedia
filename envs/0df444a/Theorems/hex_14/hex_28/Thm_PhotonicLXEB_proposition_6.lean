-- Prove2me | Theorems.hex_14.hex_28.Thm_PhotonicLXEB_proposition_6
-- name    : PhotonicLXEB.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:10.857753+00:00
-- url     : https://prove2.me/theorems/1428d61a-5fa1-59e3-885a-70147fa6575c
-- title:
--   Proposition 6: $\mathrm{AC}_{\mathrm{SBS}}(m,n,m)=\Omega(mn/(m+n))$ and $O(\sqrt{mn})$
-- statement:
--   There are absolute constants $c,C>0$ such that for all $m\ge3$ and $n\ge12$
--   $$c\,\frac{mn}{m+n}\le\mathrm{AC}_{\mathrm{SBS}}(m,n,m)\le C\sqrt{mn}.$$
--
--   Differences from the source:
--   - reading: AC_SBS(m, n, m) = Ω(mn/(m + n)) and = O(√(mn)), two-variable asymptotic notation → ∃ c > 0, ∃ C > 0, ∀ m ≥ 3, ∀ n ≥ 12: c·mn/(m+n) ≤ AC_SBS(m,n,m) ≤ C·√(mn); reason: the paper proves (97) from Proposition 12, whose bounds hold on m ≥ 3, n ≥ 12; uniform constants on that domain imply every eventual form (e.g. c = √2/108, C = 3 + (3/2)√(2π) follow from (D78))
-- source:
--   arXiv:2604.15258v2, Proposition 6, p. 21

import Mathlib
import Definitions.hex_11.hex_69.Def_PhotonicLXEB_sbs

namespace PhotonicLXEB

/-- **Proposition 6**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 6, Eqs. (97a)–(97b), p. 21. With the number of uniform two-mode squeezing sources equal
to the number of modes `m`, `AC_SBS(m, n, m) = Ω(mn/(m + n))` and `AC_SBS(m, n, m) = O(√(mn))`,
read as two-sided bounds with absolute constants on the domain `m ≥ 3`, `n ≥ 12` of the proof
(Proposition 12): there are `c, C > 0` with `c·mn/(m + n) ≤ AC_SBS(m, n, m) ≤ C·√(mn)`. -/
theorem proposition_6 :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 3 ≤ m → 12 ≤ n →
      c * ((m : ℝ) * n / ((m : ℝ) + n)) ≤ acSBS m n m ∧
        acSBS m n m ≤ C * Real.sqrt ((m : ℝ) * n) := by sorry

end PhotonicLXEB
