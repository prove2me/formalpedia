-- Prove2me | Theorems.hex_1e.hex_34.Thm_ElliottHalberstam_card_properPowers_le
-- name    : ElliottHalberstam.card_properPowers_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:30:21.698189+00:00
-- url     : https://prove2.me/theorems/1e34755d-d2d6-5661-adff-861ac5d541ed
-- title:
--   Proper prime powers in a class are k-th powers with 2 ≤ k ≤ log₂ X
-- statement:
--   For $X, q \in \mathbb{N}$ and $a \in \mathbb{Z}/q\mathbb{Z}$, the number of proper prime powers $p^k \le X$ ($k \ge 2$) with $p^k \equiv a \pmod q$ satisfies
--   $$\#\mathcal{P}(X, q, a) \le \sum_{k=2}^{\lfloor \log_2 X \rfloor} \#\{1 \le m \le \lfloor X^{1/k} \rfloor : m^k \equiv a \pmod q\},$$
--   where $\lfloor X^{1/k}\rfloor$ is the integer $k$-th root (`kroot k X`).
--
--   _Role:_ splits the proper prime powers by exponent before the pair-counting bound is applied.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L95-L111

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.card_properPowers_le (X q : ℕ) (a : ZMod q) :
    #(properPowers X q a) ≤
      ∑ k ∈ Icc 2 (Nat.log 2 X), #{m ∈ Icc 1 (kroot k X) | ((m ^ k : ℕ) : ZMod q) = a} := by sorry
