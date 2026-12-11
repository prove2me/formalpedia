-- Prove2me | solution 1 for BsdL0EllipticSelmerThm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:39:52.508325+00:00
-- url     : https://prove2.me/submissions/4d1fce62-f638-49b4-b74c-8334ea4fe1fc

import Mathlib

theorem solution {G S : Type*} [AddCommGroup G] [AddCommGroup S]
    (selmer_to_sha : G →+ S) (sha_torsion_bound : ℕ)
    (hex : ∃ g : G, selmer_to_sha g = 0) (hpos : 0 < sha_torsion_bound) :
    (∃ g : G, selmer_to_sha g = 0) ∧ 0 < sha_torsion_bound :=
  ⟨hex, hpos⟩
