-- Prove2me | Theorems.hex_00.hex_4a.Thm_CitySigma_fs_sound_d
-- name    : CitySigma.fs_sound_d
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:05.726167+00:00
-- url     : https://prove2.me/theorems/004a19e3-1755-551f-a2ce-a2ae9de15d6f
-- title:
--   Fiat–Shamir soundness in the ROM with d answerable challenges
-- statement:
--   Let $X$ and $A$ be finite. Suppose that for every statement $x$ without a witness and every first message $a$, at most $d$ challenges admit an accepting response. Then every $q$-query Fiat–Shamir prover, which may choose its queries and the statement adaptively, wins with probability at most $(q+1)\,d/|\mathrm{Ch}|$ over its coins and a uniformly random oracle $H : X\times A\to\mathrm{Ch}$.
-- source:
--   Fiat, Shamir, How to Prove Yourself, CRYPTO 1986, https://doi.org/10.1007/3-540-47721-7_12; random-oracle model: Bellare, Rogaway, CCS 1993, https://doi.org/10.1145/168588.168596; (q+1)/|Ch| bound standard

import Definitions.hex_13.hex_71.Def_CitySigma

namespace CitySigma

/-- **Fiat–Shamir soundness in the ROM, `d` answerable challenges.** If on every statement
without a witness, every first message has at most `d` answerable challenges, then every
`q`-query Fiat–Shamir prover (which may choose the statement adaptively) wins with
probability at most `(q + 1) · d / |Ch|`. -/
theorem fs_sound_d {Ch : Type} [Fintype Ch] [Nonempty Ch] (S : SigmaProtocol Ch)
    [Fintype S.X] [DecidableEq S.X] [Fintype S.A] [DecidableEq S.A] (d : ℕ)
    (hd : ∀ x, (¬ ∃ w, S.Rel x w) → ∀ a, (answerable S x a).card ≤ d)
    (P : FSProver S) :
    fsWin S P ≤ ((P.q : ℝ) + 1) * d / Fintype.card Ch := by sorry

end CitySigma
