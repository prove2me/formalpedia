-- Prove2me | Theorems.hex_35.hex_15.Thm_Sublemma_MO_mo_496439
-- name    : Sublemma.MO.mo_496439
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:47.8169+00:00
-- url     : https://prove2.me/theorems/3515d7c0-f5db-5c27-95a4-7c549d07885d
-- title:
--   Possible wild primes in a quartic number field
-- statement:
--   Let $K$ be a number field of degree four over $\mathbb Q$, and let $\mathfrak q$ be a prime ideal of its ring of integers above a rational prime $p$. If the ramification index $e$ is greater than one and $p\mid e$, then $p=2$ or $p=3$.
-- source:
--   https://mathoverflow.net/questions/496439

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Ideal.Int

set_option autoImplicit false
open NumberField

namespace Sublemma.MO
theorem mo_496439 : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 4 →
    ∀ p : ℕ, p.Prime → ∀ q : Ideal (𝓞 K), q.IsPrime → q.LiesOver (Ideal.span {(p : ℤ)}) →
      1 < q.ramificationIdx ℤ → p ∣ q.ramificationIdx ℤ → p = 2 ∨ p = 3 := by sorry
end Sublemma.MO
