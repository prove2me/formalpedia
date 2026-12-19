-- Prove2me | Theorems.hex_2e.hex_e2.Thm_QW01_common_encoder
-- name    : QW01.common_encoder
-- status  : Proved
-- author  : @mprotti
-- created : 2026-12-17T23:19:34.384494+00:00
-- url     : https://prove2.me/theorems/2ee2de1b-a7ee-5b1c-9a1c-464723377711
-- title:
--   One full-rate encoder for each pair and none for the triple
-- statement:
--   Let $p\ge5$ be prime and let $I=\{0,1,2\}$. For each $i\in I$, the set $\mathcal U_i$ of admissible lifts must be nonempty. Let $N_U$ be the three-site channel of lift $U$. The encoder $E$ maps one logical site to three physical sites. A decoder $R$ maps three sites back to one. Both range over arbitrary trace-preserving finite Kraus channels, and $\mathrm{id}$ acts on every matrix in $M_p(\mathbb C)$.
--
--   For every nonempty $S\subseteq I$ with $|S|\le2$, prove
--   $$
--   \exists E\quad\forall i\in S\quad\forall U\in\mathcal U_i\quad\exists R\qquad R\circ N_U\circ E=\mathrm{id}.
--   $$
--   For $|S|=3$, prove
--   $$
--   \forall (U_i)_{i\in I}\in\prod_{i\in I}\mathcal U_i\quad\neg\exists E\quad\forall i\in S\quad\exists R_i\qquad R_i\circ N_{U_i}\circ E=\mathrm{id}.
--   $$
--   One encoder works for any chosen pair through every allowed phase choice. No encoder works for the triple even with all three lifts fixed in advance.
-- source:
--   One encoder for any pair, none for the triple. Private research note prepared for Matthew Protti, 17 December 2026, p. 1, main theorem, with the lift-independent construction on p. 3 and the converse on p. 4. AI-assisted derivation.

import Definitions.hex_fc.hex_09.Def_QW01_recovers

namespace QW01

theorem common_encoder (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    (∀ i : Fin 3, ∃ U : Gates p, valid i U) ∧
    ∀ S : Finset (Fin 3), S.Nonempty →
      (S.card ≤ 2 →
        ∃ (m : ℕ) (E : Encoder p m), tp E ∧
          ∀ i ∈ S, ∀ U : Gates p, valid i U → recovers E U) ∧
      (S.card = 3 →
        ∀ U : Fin 3 → Gates p, (∀ i, valid i (U i)) →
          ¬ ∃ (m : ℕ) (E : Encoder p m), tp E ∧
            ∀ i ∈ S, recovers E (U i)) := by sorry

end QW01
