-- Prove2me | Theorems.hex_31.hex_5d.Thm_RecoveryStorage3SUM_Adaptive_coin_bridge
-- name    : RecoveryStorage3SUM.Adaptive.coin_bridge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:35:30.230789+00:00
-- url     : https://prove2.me/theorems/315da32a-badb-4b3e-9455-b33a69a3170b
-- title:
--   The first $K$ coin draws of the word RAM are independent and uniform
-- statement:
--   Let $K\ge0$ and positive bounds $M_0,\dots,M_{K-1}$ be given. Draw a coin sequence $\omega=(\omega_c)_{c\ge0}$ of independent uniform numbers in $[0,1]$ (the coin law of the word RAM), and let
--
--   $$D_i=\min\bigl(\lfloor \omega_i M_i\rfloor,\ M_i-1\bigr),\qquad i<K,$$
--
--   be the value the RAM's `coin` instruction returns for the $i$-th coin with bound $M_i$. Then for every event $E$ on $K$-tuples,
--
--   $$\Pr_\omega\bigl[E(D_0,\dots,D_{K-1})\bigr]=\frac{|\{v\in[M_0]\times\cdots\times[M_{K-1}]:E(v)\}|}{M_0M_1\cdots M_{K-1}} .$$
--
--   So the first $K$ coin values are independent and uniform on their ranges. This identity turns the probability, over the coin law, of an event determined by finitely many coin draws into a uniform counting probability. Statements such as Lemma 2.3 (p.6) and Algorithm 1 (p.7) draw their random choices on this machine, and the identity translates them into combinatorics.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561 (word RAM with randomness, §2 p.6; Algorithm 1 p.7), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf ; coin semantics of Definitions.Def_MatroidSensOracle_WordRAM (draw, coinLaw)

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RecoveryStorage3SUM.Adaptive

open MatroidSensOracle in
theorem coin_bridge (K : ℕ) (M : Fin K → ℕ) (hM : ∀ i, 0 < M i) (E : (Fin K → ℕ) → Prop) :
    coinLaw {ω : Coins | E (fun i => draw (ω i) (M i))} =
      ENNReal.ofReal (unifProb (Fintype.piFinset fun i => Finset.range (M i)) E) := by sorry

end RecoveryStorage3SUM.Adaptive
