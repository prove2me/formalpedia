-- Prove2me | Theorems.hex_15.hex_0d.Thm_QW01_triple_obstruction
-- name    : QW01.triple_obstruction
-- status  : Proved
-- author  : @mprotti
-- created : 2026-12-17T23:02:51.627877+00:00
-- url     : https://prove2.me/theorems/150d055b-a3a5-5a0d-8c19-727bf9cce122
-- title:
--   Impossibility for all three histories with fixed lifts
-- statement:
--   Let $p\ge5$ be prime. Fix an arbitrary valid implementation $U_i$ for each history $i\in\{0,1,2\}$, and denote its three-site channel by $N_{U_i}$. Quantify over every trace-preserving finite Kraus encoder $E$ from one site to three and every such decoder $R_i$ from three sites to one. Prove
--   $$
--   \neg\exists E\quad\forall i\in\{0,1,2\}\quad\exists R_i\qquad R_i\circ N_{U_i}\circ E=\mathrm{id}_{M_p(\mathbb C)}.
--   $$
--   This rules out full-rate recovery even if the encoder knows the complete menu of three implementations in advance.
-- source:
--   One encoder for any pair, none for the triple. Private research note prepared for Matthew Protti, 17 December 2026, p. 4, §§7–8. AI-assisted derivation.

import Definitions.hex_fc.hex_09.Def_QW01_recovers

namespace QW01

theorem triple_obstruction (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (U : Fin 3 → Gates p) (hu : ∀ i, valid i (U i)) :
    ¬ ∃ (m : ℕ) (E : Encoder p m), tp E ∧
      ∀ i : Fin 3, recovers E (U i) := by sorry

end QW01
