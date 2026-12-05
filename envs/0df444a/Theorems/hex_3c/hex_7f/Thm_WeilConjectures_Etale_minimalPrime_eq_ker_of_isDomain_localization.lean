-- Prove2me | Theorems.hex_3c.hex_7f.Thm_WeilConjectures_Etale_minimalPrime_eq_ker_of_isDomain_localization
-- name    : WeilConjectures.Etale.minimalPrime_eq_ker_of_isDomain_localization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:59.580869+00:00
-- url     : https://prove2.me/theorems/3c7f3b00-d025-5bb7-8802-8ca58e356048
-- title:
--   A minimal prime below a prime with domain localization is the kernel
-- statement:
--   Let $\mathfrak m$ be a prime of $D$ with $D_{\mathfrak m}$ a domain and $\mathfrak q\subseteq\mathfrak m$ a minimal prime. Then $\mathfrak q$ is the kernel of $D\to D_{\mathfrak m}$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 25.1 (tag 00EU), p. 49. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false

theorem WeilConjectures.Etale.minimalPrime_eq_ker_of_isDomain_localization {D : Type} [CommRing D] (m : Ideal D)
    [m.IsPrime] [IsDomain (Localization.AtPrime m)] (q : Ideal D) (hq : q ∈ minimalPrimes D)
    (hqm : q ≤ m) : q = RingHom.ker (algebraMap D (Localization.AtPrime m)) := by sorry
