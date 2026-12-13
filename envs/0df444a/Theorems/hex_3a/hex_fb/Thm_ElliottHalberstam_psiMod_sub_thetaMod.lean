-- Prove2me | Theorems.hex_3a.hex_fb.Thm_ElliottHalberstam_psiMod_sub_thetaMod
-- name    : ElliottHalberstam.psiMod_sub_thetaMod
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:30:10.541485+00:00
-- url     : https://prove2.me/theorems/3afb7b4a-e2cd-5ff0-920f-0a5c18f1c7f1
-- title:
--   ψ(x; q, a) − ϑ(x; q, a) is the sum of Λ over proper prime powers in the class
-- statement:
--   For real $x$, $q \in \mathbb{N}$ and $a \in \mathbb{Z}/q\mathbb{Z}$,
--   $$\psi(x; q, a) - \vartheta(x; q, a) = \sum_{n \in \mathcal{P}(\lfloor x \rfloor, q, a)} \Lambda(n),$$
--   where $\psi(x;q,a) = \sum_{n \le x,\, n \equiv a} \Lambda(n)$, $\vartheta(x;q,a) = \sum_{p \le x,\, p \equiv a} \log p$, and $\mathcal{P}(X, q, a)$ (`properPowers`) is the set of prime powers $p^k \le X$ with $k \ge 2$ and $p^k \equiv a \pmod q$.
--
--   _Role:_ reduces the comparison of the $\psi$ and $\vartheta$ forms of $EH(\theta)$ to counting proper prime powers.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L55-L69

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.psiMod_sub_thetaMod (x : ℝ) (q : ℕ) (a : ZMod q) :
    psiMod x q a - thetaMod x q a = ∑ n ∈ properPowers ⌊x⌋₊ q a, Λ n := by sorry
