-- Prove2me | solution 1 for TrifferentV2.fin3_elim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:29:05.284875+00:00
-- url     : https://prove2.me/submissions/84a70763-d1cc-4073-9fe2-cdc0f887a3f8

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ a : Fin 3, P a
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
