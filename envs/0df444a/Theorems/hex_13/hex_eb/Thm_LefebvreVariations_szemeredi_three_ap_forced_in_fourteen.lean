-- Prove2me | Theorems.hex_13.hex_eb.Thm_LefebvreVariations_szemeredi_three_ap_forced_in_fourteen
-- name    : LefebvreVariations.szemeredi_three_ap_forced_in_fourteen
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:31:52.007602+00:00
-- url     : https://prove2.me/theorems/13eb72fb-71a5-528f-98e3-9e1c70be1d2d
-- title:
--   Lefebvre's variations, No. 311 — on a theme by Szemerédi: every 9 elements of an interval of 14 integers contain a 3-term arithmetic progression
-- statement:
--   $$\forall A\subseteq\{0,1,\dots,13\}:\quad |A|\ge 9\ \Longrightarrow\ \exists a,\ d\ge 1:\ a,a+d,\dots,a+2d\in A.$$
--
--   Szemerédi's theorem says every set of positive upper density contains arbitrarily long arithmetic progressions; the quantitative question is how large a subset of $\{0,\dots,n-1\}$ must be to contain a 3-term progression. Writing $r_{3}(n)$ for the largest size of a subset of $n$ consecutive integers with no 3-term progression, one has $r_{3}(14)=8$ (computed by exhaustive search here; OEIS A003002, agreeing), so any 9 elements force a progression, while a 3-term-progression-free set of size 8 exists. The threshold is therefore sharp at this $n$.
--
--   **Formalization Note** The conclusion is the pattern of the parent `gowers_polynomial_pattern` with `k = 2`, copied literally: `∃ (a d : ℕ), 1 ≤ d ∧ a + 2 * d < 14 ∧ ∀ j : Fin 3, ⟨a + j * d, _⟩ ∈ A`, with `A : Finset (Fin 14)`. In place of the real hypothesis `delta * n ≤ A.card` for `n ≥ N₀(δ)`, the density hypothesis is the explicit `9 ≤ A.card` on the fixed ambient `Fin 14`; there are no real numbers and no junk values.
--
--   **Why this is a variation.** A variation of the open platform problem gowers_polynomial_pattern (Szemerédi's theorem for progressions of length k+1, in density form), in the parent's own conclusion with k=2 and the density hypothesis replaced by the explicit threshold 9 <= |A| on Fin 14, which is sharp since r_3(14)=8 (exhaustive search in Python, agreeing with the OEIS table. A finite quantitative instance of the parent; no formal link to the general theorem is claimed. The parent is open on the platform; Szemerédi's theorem itself is proved in the literature, and the platform's proved qualitative statements (e.g. Erdos142.erdos_139_szemeredi) do not give these exact values.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   E. Szemerédi, On sets of integers containing k elements in arithmetic progression, Acta Arith. 27 (1975), 199-245 (bibliographic data checked against the Acta Arithmetica / EuDML records). Values of r_3(n), the largest subsets of an interval of n integers with no 3-term progression: OEIS A003002 (value r_3(14)=8 checked against the OEIS table). The value r_3(14)=8 and the forcing statement were also checked here by exhaustive backtracking search in Python over all subsets of the interval.

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem szemeredi_three_ap_forced_in_fourteen (A : Finset (Fin 14)) (hA : 9 ≤ A.card) :
    ∃ (a d : ℕ) (_ : 1 ≤ d) (_ : a + 2 * d < 14),
      ∀ j : Fin 3,
        ∃ hlt : a + j.val * d < 14, ⟨a + j.val * d, hlt⟩ ∈ A := by
  sorry

end LefebvreVariations
