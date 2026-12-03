-- Prove2me | Theorems.hex_16.hex_79.Thm_CityPRG_nb_converse
-- name    : CityPRG.nb_converse
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-02T23:28:59.291335+00:00
-- url     : https://prove2.me/theorems/167986e1-4373-502a-bc99-76f15680bbd2
-- title:
--   Pseudorandomness implies next-bit unpredictability
-- statement:
--   For every generator $G$, position $i$ and predictor $P$: $\mathrm{Adv}^{\mathrm{nb}}_{G,i}(P)=\mathrm{Adv}^{\mathrm{prg}}_G(\mathrm{nbDist}(i,P))$.
-- source:
--   Blum, Micali, How to Generate Cryptographically Strong Sequences of Pseudo-Random Bits, SIAM J. Comput. 1984, https://doi.org/10.1137/0213053; Yao, Theory and Applications of Trapdoor Functions, FOCS 1982, https://doi.org/10.1109/SFCS.1982.45

import Mathlib
import Definitions.hex_13.hex_66.Def_CityPRG

namespace CityPRG

/-- **Pseudorandomness implies next-bit unpredictability.** For every generator `G`,
position `i` and predictor `P` for bit `i`, the next-bit advantage of `P` equals the PRG
advantage of the fixed distinguisher `nbDist i P`. -/
theorem nb_converse {S : Type} [Fintype S] [Nonempty S] {n : ℕ}
    (G : S → Fin n → Bool) (i : Fin n) (P : Pred i.val) :
    advNB G i P = advPRG G (nbDist i P) := by sorry

end CityPRG
