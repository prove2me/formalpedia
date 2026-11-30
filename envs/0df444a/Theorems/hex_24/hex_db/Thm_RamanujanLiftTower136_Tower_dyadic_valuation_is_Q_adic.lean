-- Prove2me | Theorems.hex_24.hex_db.Thm_RamanujanLiftTower136_Tower_dyadic_valuation_is_Q_adic
-- name    : RamanujanLiftTower136.Tower.dyadic_valuation_is_Q_adic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:40:40.977076+00:00
-- url     : https://prove2.me/theorems/24dbcc26-f924-53b6-9868-3232fc966cb3
-- title:
--   (3.4): $z\in Q^k\iff|\iota(z)|_2\le2^{-k}$ for $z\in\mathcal O_F$
-- statement:
--   This formalizes the sentence after (3.4): under the embedding $F\hookrightarrow\mathbb Q_2$, the $2$-adic valuation is the one defined by $Q$, so "divisibility by $Q^k$ becomes divisibility by $2^k$".
--
--   **Setting.** Let $\alpha\in\mathbb Z_2$ be the even root of $X^2+3X-2$. The embedding $\iota:F\to\mathbb Q_2$ sends $\sqrt{17}\mapsto2\alpha+3$, hence $\omega\mapsto\alpha+2$, the even root of $X^2-X-4$. Let $Q=(2,\omega)$ and let $|\cdot|_2$ be the $2$-adic absolute value.
--
--   **Statement.**
--
--   1. For every $z\in\mathcal O_F$ and every $k\ge0$,
--   $$z\in Q^k\iff |\iota(z)|_2\le2^{-k} .$$
--
--   2. In particular $|\iota(z)|_2\le1$ for every $z\in\mathcal O_F$, i.e. $\iota(\mathcal O_F)\subseteq\mathbb Z_2$.
--
--   This is the dictionary that turns the level structure at $Q$ into binary precision, $\mathcal O_F/Q^k\simeq\mathbb Z/2^k\mathbb Z$.
--
--   **Formalization Note** `embedDyadic` is the platform's embedding $F\to\mathbb Q_2$; the norm is the $2$-adic norm on `ℚ_[2]`.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.3 after (3.4): 'The image of F is dense since it contains Q, and its valuation is the one defined by Q. In these coordinates ρ is odd and η = 2/ρ has valuation one. Thus divisibility by Q^k becomes divisibility by 2^k.'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem dyadic_valuation_is_Q_adic :
    (∀ (z : OF) (k : ℕ), z ∈ Q ^ k ↔ ‖embedDyadic (z : F)‖ ≤ (2 : ℝ) ^ (-(k : ℤ))) ∧
    (∀ z : OF, ‖embedDyadic (z : F)‖ ≤ 1) := by sorry
end RamanujanLiftTower136.Tower
