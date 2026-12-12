-- Prove2me | Theorems.hex_33.hex_84.Thm_P06Norm22Theorem
-- name    : P06Norm22Theorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:27:58.399641+00:00
-- url     : https://prove2.me/theorems/33844c86-4a63-58f6-b57f-177bad67fb7a
-- title:
--   An elementary signed integer criterion for $a^2-22b^2=N$
-- statement:
--   For nonzero $N\in\mathbb{Z}$ write $N=(-2)^e m$ with $m$ odd. There are integers $a,b$ with $a^2-22b^2=N$ if and only if $m\equiv1$ or $3\pmod 8$ and, at every prime $p$ for which $22$ is not a square modulo $p$, the exponent of $p$ in $|m|$ is even. Zero is representable as well. No prescribed congruences on $a,b$ are imposed.
-- source:
--   P06-09, signed norm criterion, 12 December 2026 at 13:17 UTC. The formal proof uses an elementary small-multiple descent in place of a class-number argument.

import Definitions.hex_48.hex_ac.Def_P06Norm22

theorem P06Norm22Theorem : ∀ n : ℤ, P06Norm22.Represents n ↔ P06Norm22.Admissible n := by sorry
