-- Prove2me | Theorems.hex_08.hex_2d.Thm_CitySigma_fs_sound
-- name    : CitySigma.fs_sound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:24:05.645966+00:00
-- url     : https://prove2.me/theorems/082d1399-ac57-511f-868a-207e71002cf1
-- title:
--   Fiat–Shamir soundness in the ROM for special-sound Σ-protocols
-- statement:
--   For every special-sound Σ-protocol with finite statement and first-message sets, every $q$-query Fiat–Shamir prover wins with probability at most $(q+1)/|\mathrm{Ch}|$ over its coins and a uniformly random oracle $H : X\times A\to\mathrm{Ch}$.
-- source:
--   Fiat, Shamir, How to Prove Yourself, CRYPTO 1986, https://doi.org/10.1007/3-540-47721-7_12; random-oracle model: Bellare, Rogaway, CCS 1993, https://doi.org/10.1145/168588.168596; (q+1)/|Ch| bound standard

import Definitions.hex_13.hex_71.Def_CitySigma

namespace CitySigma

/-- **Fiat–Shamir soundness in the ROM (special-sound Σ-protocols).** For a special-sound
Σ-protocol, every `q`-query Fiat–Shamir prover wins with probability at most
`(q + 1) / |Ch|`. -/
theorem fs_sound {Ch : Type} [Fintype Ch] [Nonempty Ch] (S : SigmaProtocol Ch)
    [Fintype S.X] [DecidableEq S.X] [Fintype S.A] [DecidableEq S.A]
    (hS : S.SpecialSound) (P : FSProver S) :
    fsWin S P ≤ ((P.q : ℝ) + 1) / Fintype.card Ch := by sorry

end CitySigma
