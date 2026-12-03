-- Prove2me | Theorems.hex_3d.hex_10.Thm_MPCRO_decode
-- name    : MPCRO.decode
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:54:40.121404+00:00
-- url     : https://prove2.me/theorems/3d10858d-569f-553e-b2bf-77b1b594c41a
-- title:
--   Decoding from the cut transcript
-- statement:
--   **Decoding from the cut transcript (Lemma 5.5 and the entropy step of Theorem 5.1).** Let $P$ be an $n$-party protocol with self-delimiting messages, $S$ a set of parties and $y(D)$ inputs depending on $D \in \{0,1\}^N$. If some guesser $G$, seeing the whole oracle, $(r_a)_{a\in S}$ and the cut transcript of a run on $y(D)$, recovers every bit $D_i$ of a uniform $D$ with probability at least $0.59$, then the expected communication across the cut is at least $N/50$.
-- source:
--   Hoover, Persiano, Yeo, "On the (Quantum) Communication Complexity of Secure MPC from a Random Oracle", arXiv:2611.04052, Lemma 5.5 and the entropy argument in the proof of Theorem 5.1

import Definitions.hex_0e.hex_2b.Def_MPCRO

namespace MPCRO

open PIRLB (prob)

theorem decode {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}
    (P : Protocol n X ℓ In Out) (S : Finset (Fin n)) (N : ℕ)
    (y : (Fin N → Bool) → ∀ a, In a)
    (G : Fin N → KAQROM.Oracle X ℓ → (Fin n → Option P.Corr) → Transcript n → Bool)
    (hsd : P.SelfDelimiting)
    (hG : ∀ i, 59 / 100 ≤ prob fun p : (Fin N → Bool) × P.Coins =>
      G i p.2.1 (P.corrOn S (P.corr p.2)) (cut S (P.trans (y p.1) p.2)) = p.1 i) :
    (N : ℝ) / 50 ≤
      avg fun p : (Fin N → Bool) × P.Coins => (cost (cut S (P.trans (y p.1) p.2)) : ℝ) := by
  sorry

end MPCRO
